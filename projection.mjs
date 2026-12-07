import { projectionTables, tailTables } from './min2phase.mjs';

// Distances to the domino subgroup. Reduce edge flip and slice membership
// by 16 symmetries, and store the corner twist in the representative frame.
export function buildDistances(limit = 11, storage) {
  const {representatives, stabilizers, twistInFrame, moveTwist, moveFlip,
    sliceMove, edgeClass} = projectionTables();
  const count = representatives.length;
  const stride = 2187;
  const distances = (storage ?? new Uint8Array(count * stride)).fill(limit + 1);
  distances[stride] = 0; // class numbers start at one
  const transition = new Uint32Array(count * 18);
  for (let row = 1; row < count; row++) {
    const e = representatives[row];
    for (let m = 0; m < 18; m++) {
      transition[row * 18 + m] = edgeClass[(sliceMove[(e >>> 11)*18+m] << 11) | moveFlip[(e & 2047)*18+m]];
    }
  }
  const twistAfter = new Uint16Array(18 * 16 * stride);
  for (let m = 0; m < 18; m++) {
    for (let frame = 0; frame < 16; frame++) {
      for (let t = 0; t < stride; t++) {
        twistAfter[(m * 16 + frame) * stride + t] = twistInFrame[moveTwist[t*18+m]*16+frame];
      }
    }
  }
  const frontier = new Uint16Array(stride);
  // The suffix index enumerates all paths ending with the representative R
  // quarter turn. Its symmetry orbit covers every non-subgroup final turn.
  // Seed seven BFS layers directly and expand from that boundary only.
  let active = new Uint8Array(count);
  const {suffixPaths,suffixKeys}=tailTables();
  const powers=Array.from({length:8},(_,i)=>18**i);
  for(let i=0;i<suffixPaths.length;i++) {
    const key=suffixKeys[i], code=suffixPaths[i];
    let depth=7;
    while(code<powers[depth])depth--;
    if(depth>limit || distances[key]<=depth)continue;
    distances[key]=depth;
    const row=Math.floor(key/stride), t=key-row*stride;
    active[row]=1;
    for(let mask=stabilizers[row]&~1;mask;mask&=mask-1) {
      const frame=31-Math.clz32(mask&-mask);
      distances[row*stride+twistInFrame[t*16+frame]]=depth;
    }
  }
  for (let depth = 7; depth < limit; depth++) {
    if (depth >= 9) {
      // Late BFS layers are dense. Pull from known neighbours, removing
      // each newly reached twist from this row's remaining candidates.
      for (let row = 1; row < count; row++) {
        let n = 0;
        const base = row * stride;
        for (let t = 0; t < stride; t++) {
          if (distances[base+t] > depth) frontier[n++] = t;
        }
        for (let m = 0; m < 18 && n; m++) {
          const e = transition[row*18+m], dest = (e>>>4)*stride;
          const rot = (m*16+(e&15))*stride;
          let remaining = 0;
          for (let j = 0; j < n; j++) {
            const t = frontier[j];
            if (distances[dest+twistAfter[rot+t]] === depth) distances[base+t] = depth+1;
            else frontier[remaining++] = t;
          }
          n = remaining;
        }
      }
      continue;
    }
    const next = new Uint8Array(count);
    for (let row = 1; row < count; row++) {
      if (!active[row]) continue;
      let n = 0;
      const base = row * stride;
      for (let t = 0; t < stride; t++) {
        if (distances[base+t] === depth) frontier[n++] = t;
      }
      for (let m = 0; m < 18; m++) {
        const edge = transition[row*18+m], to = edge >>> 4;
        const dest = to * stride, rot = (m*16+(edge&15))*stride;
        const sym = stabilizers[to] & ~1;
        for (let j = 0; j < n; j++) {
          const t = twistAfter[rot+frontier[j]];
          if (distances[dest+t] <= depth+1) continue;
          distances[dest+t] = depth+1;
          next[to] = 1;
          for (let mask = sym; mask; mask &= mask-1) {
            const frame = 31 - Math.clz32(mask & -mask);
            distances[dest+twistInFrame[t*16+frame]] = depth+1;
          }
        }
      }
    }
    active = next;
  }
  return distances;
}

