// DESIGN: (1) port formulajs/fast-formula-parser: too big, wrong coercions. (2) CHOSEN: recursive-descent
// parser + memoized evaluator + static cycle check by per-cell reachability (<=200 formulas, O(F^2) trivial).
// (3) Shunting-yard + Tarjan: same semantics, more code. Errors are {e:code}, blank is null.
import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const DV='#DIV/0!',VL='#VALUE!',RF='#REF!',NM='#NAME?',NA='#N/A',NU='#NUM!',CI='#CIRC!';
const err=c=>({e:c}),isE=v=>v&&v.e,fl=Math.floor;
const TK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![\w.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function parse(s){
 const ts=[];let m,i=0;TK.lastIndex=0;
 while(TK.lastIndex<s.length&&(m=TK.exec(s)))ts.push(m);
 const op=v=>ts[i]&&ts[i][5]===v;
 const bin=(nx,ops)=>()=>{let a=nx();while(ts[i]&&ops.includes(ts[i][5]))a=['b',ts[i++][5],a,nx()];return a;};
 const prim=()=>{
  const t=ts[i++];
  if(!t)throw 0;
  if(t[1])return['l',+t[1]];
  if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
  if(t[3]){const z=t[3].replaceAll('$','').split(':'),p=at(z[0]),q=at(z[1]||z[0]);return['g',[Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1])],z[1]?0:1];}
  if(t[4]){
   const w=t[4].toUpperCase();
   if(op('(')){i++;const a=[];if(!op(')')){a.push(cmp());while(op(',')){i++;a.push(cmp());}}i++;return['f',w,a];}
   if(w==='TRUE')return['l',true];
   if(w==='FALSE')return['l',false];
   return['m',w];
  }
  if(t[5]==='('){const e=cmp();i++;return e;}
  throw 0;
 };
 const un=()=>(op('-')||op('+')?['n',ts[i++][5],un()]:prim());
 const pc=()=>{let a=un();while(op('%')){i++;a=['p',a];}return a;};
 const pw=bin(pc,['^']),pd=bin(pw,['*','/']),sm=bin(pd,['+','-']),cc=bin(sm,['&']),cmp=bin(cc,['=','<>','<','>','<=','>=']);
 return cmp();
}
const days=(y,m,d)=>{y-=m<=2?1:0;const e=fl(y/400),o=y-e*400;return e*146097+o*365+fl(o/4)-fl(o/100)+fl((153*(m+(m>2?-3:9))+2)/5)+d-1-719468;};
const civil=z=>{z+=719468;const e=fl(z/146097),de=z-e*146097,o=fl((de-fl(de/1460)+fl(de/36524)-fl(de/146096))/365),dy=de-(365*o+fl(o/4)-fl(o/100)),mp=fl((5*dy+2)/153),m=mp+(mp<10?3:-9);return[o+e*400+(m<=2?1:0),m,dy-fl((153*mp+2)/5)+1];};
const EP=days(1899,12,30);
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toN=v=>typeof v==='number'?v:v==null?0:isE(v)?v:typeof v==='boolean'?v?1:0:(m=>m?m[2]?+m[1]/100:+m[1]:err(VL))(NT.exec(v));
const nT=n=>n===0?'0':String(Number(n.toPrecision(15)));
const toT=v=>typeof v==='string'?v:v==null?'':isE(v)?v:typeof v==='boolean'?(v?'TRUE':'FALSE'):nT(v);
const toB=v=>typeof v==='boolean'?v:isE(v)?v:v==null?false:typeof v==='number'?v!==0:(u=>u==='TRUE'?true:u==='FALSE'?false:err(VL))(v.toUpperCase());
const df=v=>typeof v==='number'?0:typeof v==='string'?'':false;
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const ord=(a,b)=>{if(a==null||b==null){if(a==null&&b==null)return 0;if(a==null)a=df(b);else b=df(a);}const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x===1){const u=a.toLowerCase(),w=b.toLowerCase();return u<w?-1:u>w?1:0;}const p=+a,q=+b;return p<q?-1:p>q?1:0;};
const fin=x=>Number.isFinite(x)?x:err(NU),wh=v=>isE(v)?v:Math.trunc(v);
function wb(text){
 const cells=new Map(),ord=[];
 for(const line of text.split('\n')){
  if(!line)continue;
  const[ref,s]=line.split('\t'),x={c:ref.charCodeAt(0)-64,r:+ref.slice(1),k:ref};
  if(s[0]==='='){x.a=parse(s.slice(1));ord.push(x);}
  else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
  cells.set(x.r*32+x.c,x);
 }
 const L=[...cells.values()].filter(x=>x.a);
 for(const f of L){
  const s=new Set(),w=n=>{
   if(n[0]==='g'){const q=n[1];for(const g of L)if(g.c>=q[0]&&g.c<=q[2]&&g.r>=q[1]&&g.r<=q[3])s.add(g);}
   else if(n[0]==='b'){w(n[2]);w(n[3]);}
   else if(n[0]==='n'||n[0]==='p')w(n[2]);
   else if(n[0]==='f')for(const a of n[2])w(a);
  };
  w(f.a);f.d=[...s];
 }
 for(const f of L){
  const s=new Set(),st=[...f.d];
  while(st.length){const x=st.pop();if(x===f){f.o=1;break;}if(!s.has(x)){s.add(x);st.push(...x.d);}}
 }
 const get=(c,r)=>{const x=cells.get(r*32+c);if(!x)return null;if(!x.a)return x.v;if(x.o||x.b)return err(CI);if(x.v===void 0){x.b=1;const v=ev(x.a);x.b=0;x.v=v==null?0:v;}return x.v;};
 const rc=n=>n[0]==='g'?n[1]:null;
 const all=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o;};
 const nums=a=>{const o=[];for(const n of a){const q=rc(n);if(q)for(const v of all(q)){if(isE(v))return v;if(typeof v==='number')o.push(v);}else{const v=toN(ev(n));if(isE(v))return v;o.push(v);}}return o;};
 const sameT=(a,b)=>a!=null&&b!=null&&!isE(a)&&!isE(b)&&rk(a)===rk(b);
 const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(!sameT(x,v))continue;const o=ord(x,v);if(!t){if(!o)return k;}else if(t>0?o<=0:o>=0)f=k;else break;}return f;};
 const nf=f=>a=>{const x=nums(a);return isE(x)?x:f(x);};
 const sm=x=>x.reduce((s,y)=>s+y,0);
 const part=(a,k)=>{if(a.length!==1)return err(VL);let n=toN(ev(a[0]));if(isE(n))return n;n=fl(n);return n<61||n>2958465?err(NU):civil(n+EP)[k];};
 const side=(a,l)=>{if(a.length<1||a.length>2)return err(VL);const t=toT(ev(a[0]));if(isE(t))return t;const n=a.length===2?wh(toN(ev(a[1]))):1;if(isE(n))return n;if(n<0)return err(VL);return l?t.slice(0,n):n===0?'':t.slice(-n);};
 const F={
  SUM:nf(x=>fin(sm(x))),
  AVERAGE:nf(x=>x.length?fin(sm(x)/x.length):err(DV)),
  MIN:nf(x=>x.length?x.reduce((m,y)=>y<m?y:m,x[0]):0),
  MAX:nf(x=>x.length?x.reduce((m,y)=>y>m?y:m,x[0]):0),
  COUNT:a=>{let n=0;for(const x of a){const q=rc(x);if(q)for(const v of all(q))if(typeof v==='number')n++;else{const v=ev(x);if(typeof v==='number'||typeof v==='boolean')n++;else if(typeof v==='string'&&!isE(toN(v)))n++;}}return n;},
  IF:a=>{if(a.length<2||a.length>3)return err(VL);const c=toB(ev(a[0]));if(isE(c))return c;return c?ev(a[1]):a.length===3?ev(a[2]):false;},
  VLOOKUP:a=>{if(a.length<3||a.length>4)return err(VL);const v=ev(a[0]);if(isE(v))return v;if(v==null)return err(NA);const q=rc(a[1]);if(!q)return err(VL);const col=wh(toN(ev(a[2])));if(isE(col))return col;const ap=a.length===4?toB(ev(a[3])):true;if(isE(ap))return ap;if(col<1)return err(VL);if(col>q[2]-q[0]+1)return err(RF);const k=look(v,all([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?err(NA):get(q[0]+col-1,q[1]+k);},
  INDEX:a=>{if(a.length<2||a.length>3)return err(VL);const q=rc(a[0]);if(!q)return err(VL);let row=wh(toN(ev(a[1])));if(isE(row))return row;let col=1;if(a.length===3){col=wh(toN(ev(a[2])));if(isE(col))return col;}else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1;}if(row<1||col<1)return err(VL);if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return err(RF);return get(q[0]+col-1,q[1]+row-1);},
  MATCH:a=>{if(a.length<2||a.length>3)return err(VL);const v=ev(a[0]);if(isE(v))return v;if(v==null)return err(NA);const q=rc(a[1]);if(!q)return err(VL);let t=1;if(a.length===3){t=wh(toN(ev(a[2])));if(isE(t))return t;t=Math.sign(t);}if(q[1]!==q[3]&&q[0]!==q[2])return err(NA);const k=look(v,all(q),t);return k<0?err(NA):k+1;},
  CONCAT:a=>{let s='';for(const n of a){const q=rc(n);for(const v of q?all(q):[ev(n)]){const t=toT(v);if(isE(t))return t;s+=t;}}return s;},
  LEFT:a=>side(a,1),RIGHT:a=>side(a,0),
  LEN:a=>{if(a.length!==1)return err(VL);const t=toT(ev(a[0]));return isE(t)?t:t.length;},
  DATE:a=>{if(a.length!==3)return err(VL);const p=[];for(const n of a){const x=wh(toN(ev(n)));if(isE(x))return x;p.push(x);}const[y,m,d]=p;if(y<1900||y>9999)return err(NU);const mo=y*12+m-1,yy=fl(mo/12),s=days(yy,mo-yy*12+1,1)+d-1-EP;return s<61||s>2958465?err(NU):s;},
  YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2),
 };
 function bn(op,a,b){
  if(op==='&'){const s=toT(a);if(isE(s))return s;const t=toT(b);return isE(t)?t:s+t;}
  if(op==='='||op[0]==='<'||op[0]==='>'){if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return{'=':o===0,'<>':o!==0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[op];}
  const x=toN(a);if(isE(x))return x;const y=toN(b);if(isE(y))return y;
  if(op==='+')return fin(x+y);if(op==='-')return fin(x-y);if(op==='*')return fin(x*y);if(op==='/')return y?fin(x/y):err(DV);
  if(!x&&!y)return err(NU);if(!x&&y<0)return err(DV);
  const p=Math.pow(x,y);return Number.isNaN(p)?err(NU):fin(p);
 }
 function ev(n){
  switch(n[0]){
   case 'l':return n[1];
   case 'g':return n[2]?get(n[1][0],n[1][1]):err(VL);
   case 'm':return err(NM);
   case 'n':{const v=ev(n[2]);if(n[1]==='+')return v;const x=toN(v);return isE(x)?x:x?-x:0;}
   case 'p':{const x=toN(ev(n[1]));return isE(x)?x:x/100;}
   case 'f':{const f=F[n[1]];return f?f(n[2]):err(NM);}
   case 'b':return bn(n[1],ev(n[2]),ev(n[3]));
  }
 }
 const fmt=v=>isE(v)?v.e:v===true?'TRUE':v===false?'FALSE':typeof v==='string'?JSON.stringify(v):v==null?'0':String(v||0);
 return ord.map(x=>x.k+'\t'+fmt(get(x.c,x.r))+'\n').join('');
}
for(const id of readdirSync(I).sort()){
 mkdirSync(O+'/'+id,{recursive:true});
 writeFileSync(O+'/'+id+'/values.txt',wb(readFileSync(I+'/'+id+'/workbook.txt','utf8')));
}
