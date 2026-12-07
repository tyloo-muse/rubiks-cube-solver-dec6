let dist:usize, ec:usize, ts:usize, tm:usize, fm:usize, sm:usize;
let starts:usize, keys:usize, codes:usize, frames:usize, sym:usize, mapping:usize;
let turns:usize, chunks:usize, sphere:usize, root:usize, path:usize, result:usize;
let nodes:i32, limit:i32, best:i32, found:i32, pre:i32, flipPre:i32;
const FULL:u32=612220032;
const MASK:u32=(1<<21)-1;
export function setup(p:usize,e:usize,t:usize,mt:usize,mf:usize,ms:usize,
   b:usize,k:usize,co:usize,fr:usize,sy:usize,mp:usize,
   mv:usize,ch:usize,sp:usize,r:usize,pa:usize,re:usize):void {
  dist=p;ec=e;ts=t;tm=mt;fm=mf;sm=ms;starts=b;keys=k;codes=co;frames=fr;sym=sy;mapping=mp;
  turns=mv;chunks=ch;sphere=sp;root=r;path=pa;result=re;
}
@inline function cm(a:v128,b:v128):v128{
  const pos=i8x16.splat(15);
  const z=i8x16.add(i8x16.swizzle(a,v128.and(b,pos)),v128.andnot(b,pos));
  const mod=i8x16.splat(48);
  return i8x16.sub(z,v128.and(i8x16.ge_u(z,mod),mod));
}
@inline function em(a:v128,b:v128):v128{
  const pos=i8x16.splat(15);
  return v128.xor(i8x16.swizzle(a,v128.and(b,pos)),v128.andnot(b,pos));
}
// In the subgroup all orientations vanish. Positions 8..11 of the edges
// hold a permutation of the four slice pieces.
@inline function cubieHash(c:v128,e:v128):u64{
  let h=u64(i64x2.extract_lane(c,0))*0x9e3779b97f4a7c15;
  h^=u64(i64x2.extract_lane(e,0))*0xc2b2ae3d27d4eb4f;
  h^=u64(u32(i32x4.extract_lane(e,2)))*0x165667b19e3779f9;
  h^=h>>33; h*=0xff51afd7ed558ccd; return h^(h>>33);
}
@inline function slot(hash:u64):usize{
  let idx=u32(hash)&MASK;
  const tag=u32(hash>>32);
  while(true){
    const a=sphere+idx*8;
    if(load<u32>(a+4)==0 || load<u32>(a)==tag)return a;
    idx=(idx+1)&MASK;
  }
  return 0;
}
function sphereDFS(c:v128,e:v128,last:i32,depth:i32,code:u32):void{
  const hash=cubieHash(c,e),p=slot(hash), old=load<u32>(p+4);
  if(!old || code<old){store<u32>(p,u32(hash>>32));store<u32>(p+4,code);}
  if(depth==7)return;
  for(let m=0;m<18;m++){
    const f=m/3;
    if(f==last||f==last-3||(f%3!=0 && m%3!=1))continue;
    const p=turns+m*32;
    sphereDFS(cm(c,v128.load(p)),em(e,v128.load(p+16)),f,depth+1,code*18+m);
  }
}
export function prepare():void{
  const c=v128.load(root), e=v128.load(root+16);
  sphereDFS(c,e,12,0,1);
  // For each three- or four-turn word the low base-18 digit executes first.
  for(let n=1;n<=4;n++){
    const count=n==1?18:n==2?324:n==3?5832:104976;
    const dest=n==4?5832:0;
    for(let i=count-1;i>=0;i--){
      const pv=chunks+(i/18)*32, m=turns+(i%18)*32, to=chunks+(dest+i)*32;
      const pc=n==1?c:v128.load(pv), pe=n==1?e:v128.load(pv+16);
      v128.store(to,cm(v128.load(m),pc));v128.store(to+16,em(v128.load(m+16),pe));
    }
  }
}
// Append a turn to a reduced word. Opposite faces commute, so a turn can
// merge with the penultimate move if the last turn is on its opposite.
function appendReduced(tmp:usize, n:i32, m:i32):i32 {
  const face=m/3;
  let at=n-1;
  if(at>=0 && i32(load<u8>(tmp+at))/3==(face+3)%6)at--;
  if(at>=0 && i32(load<u8>(tmp+at))/3==face){
    const power=(m%3+i32(load<u8>(tmp+at))%3+2)%4;
    if(power!=0){store<u8>(tmp+at,face*3+power-1);return n;}
    if(at<n-1)store<u8>(tmp+at,load<u8>(tmp+n-1));
    return n-1;
  }
  store<u8>(tmp+n,m);return n+1;
}
function record(c:v128,e:v128,d:i32,s:u32,frame:i32,lastPre:i32,size:i32):void{
  let word=load<u32>(slot(cubieHash(c,e))+4);
  if(!word)return;
  const tmp=mids+32;
  memory.copy(tmp,path,d);
  let n=d;
  for(let i=0;i<size;i++){
    const m=i32(load<u16>(mapping+(frame*324+s%18)*2))%18;
    n=appendReduced(tmp,n,m);s/=18;
  }
  let x=c,y=e;
  while(word>1){
    const m=i32(word%18);word/=18;
    const inverse=m+2-2*(m%3),mv=turns+inverse*32;
    n=appendReduced(tmp,n,inverse);
    x=cm(x,v128.load(mv));y=em(y,v128.load(mv+16));
  }
  // Reduce across the second join as well, including commuting opposite turns.
  for (let i=outer-1;i>=0;i--) {
    let m=i32(load<u8>(mids+i));
    if (i==outer-1 && lastPre) m+=2-2*(m%3);
    n=appendReduced(tmp,n,m);
  }
  // Hash fingerprints are only an index. Check every hit on the full cube.
  if(n>=best || i64x2.extract_lane(x,0)!=0x0706050403020100 ||
     i64x2.extract_lane(y,0)!=0x0706050403020100 ||
     i32x4.extract_lane(y,2)!=0x0b0a0908)return;
  best=n;found=n;flipPre=lastPre;
  memory.copy(result,tmp,n);
}
let stabilizers:usize, products:usize;
export function symmetrySetup(st:usize, mult:usize):void {
  stabilizers=st;products=mult;
}
// A symmetric edge representative can have several valid coordinate frames.
// Try each corresponding suffix orbit and validate the exact cubies on a hit.
function lookup(c:v128,e:v128,key:u32,edgeFrame:u32,last:i32,d:i32):void {
    let bucket=((key^(key>>16))*0x9e3779b1)>>>11;
    while(true){
      const stored=load<u32>(keys+bucket*4);
      if(stored==key)break;
      if(!stored)return;
      bucket=(bucket+1)&MASK;
    }
    const end=load<u32>(starts+(bucket+1)*4);
    for(let i=load<u32>(starts+bucket*4);i<end;i++){
      if(++nodes>limit)return;

      const w=load<u32>(codes+i*4);
      const frame=u32(load<u8>(sym+edgeFrame*16+load<u8>(frames+i)));
      const off=mapping+frame*648;
      // Shorter suffixes in the same bucket cover the shallower splits.
      // Their leading base-18 digit is a length marker.
      if(w<FULL){
        let code=w, size=0, cc=c, ee=e, first=-1, packed:u32=0, place:u32=1;
        while(code>1){
          const digit=code%18, turn=i32(load<u16>(off+digit*2))%18;
          if(size==0)first=turn/3;
          const mv=turns+turn*32;
          cc=cm(cc,v128.load(mv));ee=em(ee,v128.load(mv+16));
          packed+=digit*place;place*=18;code/=18;size++;
        }
        if(first==last)continue;
        record(cc,ee,d,packed,frame,0,size);
        if(pre>=0){
          const mv=turns+(pre/3*3+1)*32;
          record(cm(v128.load(mv),cc),em(v128.load(mv+16),ee),d,packed,frame,1,size);
        }
        continue;
      }
      const s=w-FULL, a=u32(load<u16>(off+(s%324)*2));
      if(i32((a%18)/3)==last)continue;
      const b=u32(load<u16>(off+(s/324%324)*2));
      const hi=s/104976;
      const u=u32(load<u16>(off+(hi%324)*2))+324*(u32(load<u16>(off+(hi/324)*2))%18);
      const p=chunks+(5832+a+324*b)*32,q=chunks+u*32;
      const cc=cm(cm(c,v128.load(p)),v128.load(q)),ee=em(em(e,v128.load(p+16)),v128.load(q+16));
      record(cc,ee,d,s,frame,0,7);
      if(pre>=0){
        const m=turns+(pre/3*3+1)*32;
        record(cm(v128.load(m),cc),em(v128.load(m+16),ee),d,s,frame,1,7);
      }
    }
}
function visit(t:i32,f:i32,sl:i32,left:i32,last:i32,d:i32,c:v128,e:v128,key:u32,ef:u32):void{
  if(++nodes>limit)return;
  if(left==7){
    const row=ef>>4, t0=key-row*2187, base=ef&15;
    lookup(c,e,key,base,last,d);
    let mask=u32(load<u16>(stabilizers+row*2)) & ~1;
    while(mask && nodes<limit){
      const frame=ctz(mask);
      const key2=row*2187+u32(load<u16>(ts+(t0*16+frame)*2));
      const edgeFrame=u32(load<u8>(products+base*16+frame));
      lookup(c,e,key2,edgeFrame,last,d);
      mask &= mask-1;
    }
    return;
  }
  for(let face=0;face<6;face++){
    if(face==last||face==last-3)continue;
    for(let power=0;power<3;power++){
      const m=face*3+power;
      const ss=u32(load<u16>(sm+(sl*18+m)*2)),ff=u32(load<u16>(fm+(f*18+m)*2)),tt=u32(load<u16>(tm+(t*18+m)*2));
      const cl=load<u32>(ec+((ss<<11)+ff)*4);
      const k=(cl>>4)*2187+u32(load<u16>(ts+((tt<<4)+(cl&15))*2));
      const h=i32(u32(load<u8>(dist+k)));
      if(h>left)break;
      if(h==left)continue;
      const mv=turns+m*32;
      store<u8>(path+d,m);
      visit(tt,ff,ss,left-1,face,d+1,cm(c,v128.load(mv)),em(e,v128.load(mv+16)),k,cl);
      if(nodes>=limit)return;
    }
  }
}
export function run(t:i32,f:i32,sl:i32,depth:i32,bound:i32,lastPre:i32,cap:i32):i32{
  outer=0;best=bound;found=-1;pre=lastPre;nodes=0;limit=cap;
  const cl=load<u32>(ec+((sl<<11)+f)*4),k=(cl>>4)*2187+u32(load<u16>(ts+((t<<4)+(cl&15))*2));
  if(i32(load<u8>(dist+k))<=depth)visit(t,f,sl,depth,12,0,v128.load(root),v128.load(root+16),k,cl);
  store<i32>(result+32,found);store<i32>(result+36,flipPre);
  return nodes+1;
}

let masks:usize,rev:usize,trits:usize,mids:usize,requested:i32,outer:i32;
export function middleSetup(a:usize,b:usize,c:usize,p:usize):void{
  masks=a;rev=b;trits=c;mids=p;
}
function leftDFS(c:v128,e:v128,n:i32,last:i32,lastMove:i32):void{
  if(n==0){
    // A left factor in H can be absorbed by the middle solution. For a
    // quarter turn, the opposite power is tested by the half-turn lookup.
    const mask=i8x16.bitmask(i64x2.shl(e,4))&4095;
    const raw=i8x16.bitmask(i64x2.shl(e,3))&2047;
    const a=i8x16.bitmask(i64x2.shl(c,3))&127,b=i8x16.bitmask(i64x2.shl(c,2))&127;
    const t=i32(load<u16>(trits+a*2))+2*i32(load<u16>(trits+b*2));
    const f=i32(load<u16>(rev+raw*2)),sl=i32(load<u16>(masks+mask*2));
    const cl=load<u32>(ec+((sl<<11)+f)*4),k=(cl>>4)*2187+u32(load<u16>(ts+((t<<4)+(cl&15))*2));

    pre=lastMove;
    const h=i32(load<u8>(dist+k));
    if(h<=requested)visit(t,f,sl,requested,12,0,c,e,k,cl);
    return;
  }
  for(let m=0;m<18;m++){
    const f=m/3;
    if(f==last||f==last-3)continue;
    if(n==1 && (f%3==0 || m%3!=0))continue;
    store<u8>(mids+outer-n,m);
    const mv=turns+m*32;
    leftDFS(cm(v128.load(mv),c),em(v128.load(mv+16),e),n-1,f,m);
    if(++nodes>=limit)return;
  }
}
export function middle(outerDepth:i32,rightDepth:i32,bound:i32,cap:i32):i32{
  outer=outerDepth;requested=rightDepth;best=bound;found=-1;nodes=0;limit=cap;
  if(outer==1){
    // Only the four side-face quarter turns are distinct at the subgroup join.
    const c=v128.load(root),e=v128.load(root+16);
    let remaining=4;
    for(let m=3;m<18;m+=3){
      if(m==9)continue;
      limit=nodes+(cap-nodes)/remaining--;
      store<u8>(mids,m);
      const mv=turns+m*32;
      leftDFS(cm(v128.load(mv),c),em(v128.load(mv+16),e),0,m/3,m);
    }
  }else if(outer<5){
    leftDFS(v128.load(root),v128.load(root+16),outer,12,-1);
  }else{
    // Give each possible first move a share, returning unused work to the
    // remaining branches. A short budget still visits all faces and powers.
    const c=v128.load(root),e=v128.load(root+16);
    for(let m=0;m<18 && nodes<cap;m++){
      limit=nodes+(cap-nodes)/(18-m);
      const mv=turns+m*32;
      store<u8>(mids,m);
      leftDFS(cm(v128.load(mv),c),em(v128.load(mv+16),e),outer-1,m/3,m);
    }
  }
  store<i32>(result+32,found);
  return nodes+1;
}
