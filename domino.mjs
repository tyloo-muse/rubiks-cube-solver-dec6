import {readFileSync} from 'node:fs';
import {projectionTables,tailTables,leftTurn,searchGeometry} from './min2phase.mjs';
import {buildDistances} from './projection.mjs';
let core, root, result, info, distances;
export function prepareDomino(){
  if(core)return distances;
  const {moveFlip,moveTwist,sliceMove,edgeClass,twistInFrame,representatives,stabilizers}=projectionTables();
  const {bucketStarts,bucketKeys,suffixPaths,suffixFrames,SymMove,SymMult,SymMultInv,moveCube}=tailTables();
  core=new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('./domino.wasm',import.meta.url))),{}).exports;
  let top=65536;
  function alloc(n){const p=top;top+=Math.ceil(n/16)*16;return p;}
  const n=representatives.length*2187,p=alloc(n);
  const arrays=[edgeClass,twistInFrame,moveTwist,moveFlip,Uint16Array.from(sliceMove),
    bucketStarts,bucketKeys,suffixPaths,suffixFrames];
  const offsets=arrays.map(a=>alloc(a.byteLength));
  const sy=alloc(256),mp=alloc(16*324*2),mv=alloc(18*32),ch=alloc((5832+104976)*32),sp=alloc((1<<21)*8),r=alloc(32),pa=alloc(32),re=alloc(48);
  const ma=alloc(4096*2),rv=alloc(2048*2),tr=alloc(128*2),mi=alloc(64);
  const st=alloc(stabilizers.length*2), mult=alloc(256);
  core.memory.grow(Math.ceil(top/65536));
  const mem=core.memory.buffer,bytes=new Uint8Array(mem);
  for(let i=0;i<arrays.length;i++)bytes.set(new Uint8Array(arrays[i].buffer,arrays[i].byteOffset,arrays[i].byteLength),offsets[i]);
  distances=buildDistances(9,new Uint8Array(mem,p,n));
  for(let i=0;i<16;i++)for(let j=0;j<16;j++)bytes[sy+i*16+j]=SymMult[i][SymMultInv[0][j]];
  const mapping=new Uint16Array(mem,mp,16*324);
  for(let f=0;f<16;f++)for(let i=0;i<324;i++)mapping[f*324+i]=SymMove[f][i%18]+18*SymMove[f][i/18|0];
  for(let m=0;m<18;m++){bytes.set(moveCube[m].ca,mv+m*32);bytes.set(moveCube[m].ea,mv+m*32+16);}
  root=new Uint8Array(mem,r,32);result=new Uint8Array(mem,re,32);info=new Int32Array(mem,re+32,4);
  for(let j=0;j<12;j++){if(j<8)root[j]=j;root[j+16]=j;}
  core.setup(p,...offsets,sy,mp,mv,ch,sp,r,pa,re);
  new Uint16Array(mem,ma,4096).set(searchGeometry().slices);
  const flip=new Uint16Array(mem,rv,2048),trit=new Uint16Array(mem,tr,128);
  for(let i=0;i<2048;i++){let x=0;for(let j=0;j<11;j++)x=2*x+((i>>j)&1);flip[i]=x;}
  for(let i=0;i<128;i++){let x=0;for(let j=0;j<7;j++)x=3*x+((i>>j)&1);trit[i]=x;}
  new Uint16Array(mem,st,stabilizers.length).set(stabilizers);
  for(let f=0;f<16;f++)bytes.set(SymMult[f],mult+16*f);
  core.symmetrySetup(st,mult);
  core.middleSetup(ma,rv,tr,mi);
  core.prepare();
  return distances;
}
function premoves(base,depth){
  const frames=[{c:base,pre:[]}];
  function extend(c,pre,last){
    if(pre.length>=depth)return;
    for(let m=0;m<18;m++){
      const f=m/3|0;
      if(f===last||f===last-3||f===last+3)continue;
      const allow=(0x36FB7>>>m&1)===0;
      if(!allow && pre.length+1===depth)continue;
      const cc=leftTurn(m,c), seq=pre.concat(m);
      if(allow)frames.push({c:cc,pre:seq});
      extend(cc,seq,f);
    }
  }
  extend(base,[],12);return frames;
}
export function polish(cube,engine,incumbent,budget,preLimit=2,start=10){
  if(!core)prepareDomino();
  const {urfMove}=projectionTables();
  const frames=engine.urfCubieCube.map(c=>premoves(c,preLimit));
  let best=incumbent, spent=0;
  for(let d=start; d<=Math.min(16,best.length-1);d++){
    for(let f=0;f<6;f++){
      for(const {c,pre} of frames[f]){
        if(d-pre.length<7)continue;
        root.set(c.ca);root.set(c.ea,16);
        const k=core.run(c.getTwst(),c.getFlip(),c.getSlice(),d-pre.length,best.length-pre.length,
            pre.at(-1)??-1,budget-spent);
        spent+=k;
        if(info[0]>=0){
          const p=Array.from(result.slice(0,info[0])),q=pre.slice().reverse();
          if(info[1])q[0]+=2-2*(q[0]%3);
          let path=p.concat(q).map(m=>urfMove[f][m]);if(f>=3)path.reverse();
          if(!cube.clone().apply(path).isSolved())throw Error('WASM replay failed');
          best=path;
        }
        if(spent>=budget)return best;
      }
    }
  }
  return best;
}

export function classic(cube,engine,best,budget,schedule){
 const allowance=budget;
 if(!core)prepareDomino();
 const {urfMove}=projectionTables();
 let calls=6*schedule.reduce((sum,split)=>sum+(split[2]??1),0);
 for(const [a,b,weight=1] of schedule){
  for(let f=0;f<6;f++){
   const c=engine.urfCubieCube[f];root.set(c.ca);root.set(c.ea,16);
   const cost=core.middle(a,b,best.length,Math.max(1,Math.floor(budget*weight/calls)));
   budget-=Math.min(budget,cost);calls-=weight;
   engine.centerWork=allowance-budget;
   if(info[0]>=0){
     let path=Array.from(result.slice(0,info[0]),m=>urfMove[f][m]);
     if(f>=3)path.reverse();
     if(!cube.clone().apply(path).isSolved())throw Error('middle replay');
     best=path;
     if(best.length<=16)return best;
   }
  }
 }
 return best;
}

// Search a whole phase-one subtree and join every hit to the subgroup ball
// without unpacking the seven suffix turns on the JS side.
export function finishInDomino(c,depth,bound,lastPre,budget) {
  root.set(c.ca);root.set(c.ea,16);
  const used=core.run(c.getTwst(),c.getFlip(),c.getSlice(),depth,bound,lastPre,budget);
  return {used, path:info[0]<0?null:Array.from(result.subarray(0,info[0])), flip:info[1]};
}
