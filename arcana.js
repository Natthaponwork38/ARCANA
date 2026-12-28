(() => {
'use strict';
const $=id=>document.getElementById(id), app=$('app'), world=$('world'), trace=$('trace'), pen=trace.getContext('2d');
const PI=Math.PI,TAU=PI*2,S=Math.sin,C=Math.cos,R=Math.random,clamp=(x,a,b)=>Math.max(a,Math.min(b,x)),mix=(a,b,t)=>a+(b-a)*t,rand=(a,b)=>mix(a,b,R());
const modes=[
 {name:'Arcane Spellcasting',short:'Spells',glyph:'✧',instruction:'Drag to rotate. Tap to release its light.'},
 null, // retired realm index (keeps existing numeric realm identities)
 {name:'Mystic Orb',short:'Orb',glyph:'◉',instruction:'Touch to awaken the aether. Drag to rotate.'},
 {name:'Arcane Portal',short:'Portal',glyph:'◎',instruction:'Touch the gateway to unlock another realm.'},
 {name:'Wizard’s Observatory',short:'Stars',glyph:'✦',instruction:'Drag through the stars. Tap a star to link it.'},
 {name:'Celestial Whale',short:'Whale',glyph:'◇',instruction:'Drag to orbit. Tap to scatter stardust.'},
 {name:'Event Horizon',short:'Black Hole',glyph:'◌',instruction:'Drag to orbit. Tap to feed the singularity.'},
 {name:'Elemental Orb',short:'Elements',glyph:'✺',instruction:'Choose an element. Tap to release its energy.'}];
const expanded=[0,2,3,4,5,6,7];
let element=0;
const elements=[['Fire','#ff8b38'],['Water','#41d5ff'],['Lightning','#c0a9ff'],['Aether','#80ffd5']];
const palettes=[['#fadca6','#e8ad55','#fff8d9','#e8c58e'],['#ffab42','#ff642a','#fff1bc','#e64c28'],['#a5dfff','#a890fa','#ebfcff','#658cfd'],['#98ffd7','#4ec7a3','#f5f9cf','#7a9bf8'],['#99b9ff','#bca4fa','#ffdfad','#6b83be'],['#7af5f0','#6b94ff','#defff9','#ffdb9d'],['#ffb95f','#ed722d','#fff3c1','#d486f8'],['#ffac53','#ff7b43','#fff8dc','#fbc46d']];
const spells=[['Ignis','Fire','#ffc371'],['Voltaris','Lightning','#81cfff'],['Vortalis','Aether','#c3a2ff'],['Luminara','Light','#fff2c7']];
const realms=[['Verdant Wilds','#77f7ca'],['Frost Sanctum','#9de3ff'],['Astral Sea','#be9dff'],['Ember Kingdom','#ffc08b']];
const aura=['#a7cfff','#8bffd1','#ffc27c','#c6a6ff'];
const hex=h=>[parseInt(h.slice(1,3),16)/255,parseInt(h.slice(3,5),16)/255,parseInt(h.slice(5,7),16)/255];
const PAL=palettes.map(p=>p.map(hex)), wash=palettes.map(p=>p[1]);
let W=1,H=1,dpr=1, mode=0,quality='balanced',radiance=1.1,immersion=false,muted=true,auto=true,page=0,realm=0,opened=false,orbHue=0,energy=0,accent=null,accentMix=0,t=0,orbitTime=0,zoom=1,zoomTo=1,rx=0,ry=0,rxTo=0,ryTo=0,spin=0,prev=0, morph=1, pointer=null, startPoint=null, pointers=new Map(), pinch=0, sparks=[], nodes=[], linked=[], toastTimer,audioCtx,turn=0;
const canvas=document.createElement('canvas');world.appendChild(canvas);
let gl=null;try{gl=canvas.getContext('webgl',{alpha:true,antialias:false,premultipliedAlpha:true,preserveDrawingBuffer:false,powerPreference:'high-performance'})}catch(_){}
let ctx=null,program,buffer,attrs,uni,renderCanvas=canvas;
function fallback(){gl=null;const next=document.createElement('canvas');world.replaceChildren(next);renderCanvas=next;ctx=next.getContext('2d',{alpha:true});if(!ctx){$('fallback').hidden=false;return false}return true}
function shader(type,src){const s=gl.createShader(type);gl.shaderSource(s,src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));return s}
if(gl)try{
 program=gl.createProgram();gl.attachShader(program,shader(gl.VERTEX_SHADER,'attribute vec2 aPos; attribute float aSize; attribute vec4 aColor; varying vec4 vCol; varying float vSize; void main(){gl_Position=vec4(aPos,0.,1.);gl_PointSize=abs(aSize);vCol=aColor;vSize=aSize;}'));gl.attachShader(program,shader(gl.FRAGMENT_SHADER,'precision mediump float; varying vec4 vCol; varying float vSize; void main(){vec2 p=(gl_PointCoord-.5)*2.; float r=length(p); if(r>1.)discard; if(vSize<0.){float glow=exp(-r*r*3.2)*(1.-smoothstep(.55,1.,r))*vCol.a;gl_FragColor=vec4(vCol.rgb*glow,glow);return;} float core=exp(-r*r*10.5); float halo=exp(-r*r*3.5)*.37; float cross=(exp(-abs(p.x)*35.-abs(p.y)*3.6)+exp(-abs(p.y)*35.-abs(p.x)*3.6))*.44*smoothstep(10.,20.,vSize); float a=min(1.,(core+halo+cross)*(1.-smoothstep(.72,1.,r))*vCol.a); vec3 hot=mix(vCol.rgb,vec3(1.),core*.55); gl_FragColor=vec4(hot*a,a);}'));gl.linkProgram(program);if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program));gl.useProgram(program);buffer=gl.createBuffer();attrs=['aPos','aSize','aColor'].map(k=>gl.getAttribLocation(program,k));gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE);gl.disable(gl.DEPTH_TEST);
}catch(e){fallback()}else fallback();
const MAX=40000, fields=new Float32Array(MAX*7), dots=[], stars=[], floor=[], sprites=new Map();
function sprite(c,flare=false,fog=false){const key=((Math.round(c[0]*15)<<8)|(Math.round(c[1]*15)<<4)|Math.round(c[2]*15))+(flare?4096:0)+(fog?8192:0);if(sprites.has(key))return sprites.get(key);const cv=document.createElement('canvas');cv.width=cv.height=48;const z=cv.getContext('2d'),g=z.createRadialGradient(24,24,0,24,24,24),rgb=c.map(v=>Math.round(v*255)).join(',');if(fog){g.addColorStop(0,'rgba('+rgb+',1)');g.addColorStop(.28,'rgba('+rgb+',.76)');g.addColorStop(.62,'rgba('+rgb+',.26)');g.addColorStop(1,'rgba('+rgb+',0)');z.fillStyle=g;z.fillRect(0,0,48,48);sprites.set(key,cv);return cv}g.addColorStop(0,'rgba(255,255,248,1)');g.addColorStop(.10,'rgba('+rgb+',1)');g.addColorStop(.26,'rgba('+rgb+',.72)');g.addColorStop(.52,'rgba('+rgb+',.23)');g.addColorStop(.78,'rgba('+rgb+',.09)');g.addColorStop(1,'rgba('+rgb+',0)');z.fillStyle=g;z.fillRect(0,0,48,48);if(flare){z.globalCompositeOperation='lighter';for(let vertical of [false,true]){z.save();z.translate(24,24);if(vertical)z.rotate(PI/2);let g=z.createLinearGradient(-22,0,22,0);g.addColorStop(0,'rgba('+rgb+',0)');g.addColorStop(.43,'rgba('+rgb+',.55)');g.addColorStop(.5,'rgba(255,255,248,.95)');g.addColorStop(.57,'rgba('+rgb+',.55)');g.addColorStop(1,'rgba('+rgb+',0)');z.fillStyle=g;z.beginPath();z.moveTo(-22,0);z.lineTo(0,-1.8);z.lineTo(22,0);z.lineTo(0,1.8);z.closePath();z.fill();z.restore()}}sprites.set(key,cv);return cv}
let count=0;
function add(x,y,size,c,a,fog=false,stardust=false){if(x<-50||x>W+50||y<-50||y>H+50||a<.015)return;
 if(gl){if(count>=MAX)return;let j=count++*7;fields[j]=x/W*2-1;fields[j+1]=1-y/H*2;fields[j+2]=Math.max(1,size*dpr)*(fog?-1:1);fields[j+3]=c[0];fields[j+4]=c[1];fields[j+5]=c[2];fields[j+6]=a}
 else if(ctx){if(stardust&&size<2.35){ctx.globalAlpha=Math.min(1,a*1.52);ctx.fillStyle=c.css||(c.css='rgb('+c.map(v=>Math.round(v*255)).join(',')+')');ctx.fillRect(x-size*.22,y-size*.22,Math.max(.6,size*.55),Math.max(.6,size*.55))}else if(size<3.0&&!stardust){ctx.globalAlpha=Math.min(1,a*1.75);ctx.fillStyle=c.css||(c.css='rgb('+c.map(v=>Math.round(v*255)).join(',')+')');ctx.fillRect(x-size*.22,y-size*.22,Math.max(1.05,size*.64),Math.max(1.05,size*.64))}else{ctx.globalAlpha=Math.min(1,a*1.65);ctx.drawImage(sprite(c,!fog&&size>14,fog),x-size/2,y-size/2,size,size)}}}
function begin(){count=0;if(gl){gl.viewport(0,0,renderCanvas.width,renderCanvas.height);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT)}else if(ctx){ctx.globalAlpha=1;ctx.globalCompositeOperation='source-over';ctx.clearRect(0,0,W,H);ctx.globalCompositeOperation='lighter'}}
function finish(){if(gl){gl.bindBuffer(gl.ARRAY_BUFFER,buffer);gl.bufferData(gl.ARRAY_BUFFER,fields.subarray(0,count*7),gl.DYNAMIC_DRAW);for(let k=0;k<3;k++){gl.enableVertexAttribArray(attrs[k]);gl.vertexAttribPointer(attrs[k],[2,1,4][k],gl.FLOAT,false,28,[0,8,12][k])}gl.drawArrays(gl.POINTS,0,count)}else if(ctx){ctx.globalAlpha=1;ctx.globalCompositeOperation='source-over'}}
const normal=()=> (R()+R()+R()+R()-2);
function disk(r){let a=R()*TAU,rad=Math.sqrt(R())*r;return [C(a)*rad,S(a)*rad]}
function segment(x1,y1,x2,y2,k){const f=R();return [mix(x1,x2,f)+normal()*k,mix(y1,y2,f)+normal()*k]}
function poly(n,r,angle,k){let i=Math.floor(R()*n);return segment(C(i*TAU/n+angle)*r,S(i*TAU/n+angle)*r,C((i+1)*TAU/n+angle)*r,S((i+1)*TAU/n+angle)*r,k)}
function curve(p0,p1,p2,p3,u){let v=1-u;return p0.map((p,i)=>v*v*v*p+3*v*v*u*p1[i]+3*v*u*u*p2[i]+u*u*u*p3[i])}
// Celestial whale: a continuous, original humpback-inspired surface. Shared deformation
// moves skin, filigree and stardust together, including the flukes and long pectoral fins.
const whaleProfile=[
 [0,-.03,.072,.085],[.10,-.15,.12,.14],[.22,-.20,.27,.27],
 [.36,-.13,.46,.43],[.50,-.03,.59,.53],[.64,.11,.57,.51],
 [.77,.30,.47,.42],[.88,.48,.32,.32],[.96,.59,.17,.21],[1,.63,.018,.026]
];
function profile(u,k){
 u=clamp(u,0,1);let j=0;while(j<whaleProfile.length-2&&u>whaleProfile[j+1][0])j++;
 let a=whaleProfile[j],b=whaleProfile[j+1],l=whaleProfile[Math.max(0,j-1)],r=whaleProfile[Math.min(whaleProfile.length-1,j+2)],h=b[0]-a[0],v=(u-a[0])/h;
 let m0=(b[k]-l[k])/(b[0]-l[0])*h,m1=(r[k]-a[k])/(r[0]-a[0])*h;
 return (2*v*v*v-3*v*v+1)*a[k]+(v*v*v-2*v*v+v)*m0+(-2*v*v*v+3*v*v)*b[k]+(v*v*v-v*v)*m1;
}
function bodyPoint(u,a,scale=1){
 return [-2.42+4.84*(u<.90?u:.90+.10*S((u-.90)*PI/.20)),profile(u,1)+Math.max(.012,profile(u,2))*S(a)*scale,Math.max(.012,profile(u,3))*C(a)*scale];
}
function finPoint(u,a,s,type){
 let c,w,h;
 if(type==='tail'){
  c=curve([-2.40,-.035,0],[-2.31,.05,s*.45],[-2.59,.12,s*1.02],[-2.94,.19,s*1.34],u);
  c[1]-=s*.24*u;w=(.24+.23*S(PI*u))*Math.pow(1-u,.5);h=.045*Math.pow(S(PI*u),.5)+.012;
 }else if(type==='dorsal'){
  c=curve([-.85,.19,0],[-1.04,.40,0],[-1.27,.35,0],[-1.46,-.015,0],u);
  w=.15*Math.pow(1-u,.6);h=.043*Math.pow(1-u,.6)+.008;
  return [c[0]+w*C(a),c[1],h*S(a)];
 }else{
  c=curve([.76,-.18,s*.30],[.43,-.85,s*.69],[-.30,-1.20,s*1.05],[-.98,-1.22,s*1.37],u);
  w=(.27+.13*S(PI*u))*Math.pow(1-u,.48)*(1+.035*S(u*30));h=.045*Math.pow(1-u,.7)+.009;
 }
 return [c[0]+w*C(a),c[1]+(type==='tail'?.09:-.24)*w*C(a)+h*S(a),c[2]+.12*w*C(a)*s];
}
// Smoothly anchored pectoral motion. Each fin follows a travelling bend from
// shoulder to tip, with a slower fore/aft sweep and a tiny left/right delay.
// Deform the unified particle field, not separate pieces of anatomy.
const pectoralPose=new Float64Array(3);
const finOrientation={active:false,s:1,sb:0,cb:1,ss:0,cs:1};
const smooth01=v=>{v=clamp(v,0,1);return v*v*(3-2*v)};
function pectoralMotion(x,y,z,phase){
 pectoralPose[0]=x;pectoralPose[1]=y;pectoralPose[2]=z;finOrientation.active=false;
 const az=Math.abs(z);
 // Zero influence over the back, chest interior, and tail.
 if(az<=.38||y>=.05||x<=-1.75||x>=1.40)return pectoralPose;
 const w=smooth01((az-.38)/.46)*smooth01((.05-y)/.43)*smooth01((x+1.75)/.55)*smooth01((1.40-x)/.35);
 if(w<.00001)return pectoralPose;
 const side=z<0?-1:1,u=clamp((az-.27)/1.17,0,1),lag=side*.16;
 // The tip lags the root; the two fins remain loosely coordinated rather
 // than flapping rigidly in unison. Motion is relaxed and whale-like.
 const bend=w*(.245*S(phase-u*1.70+lag)+.075*S(phase*1.31-u*2.60+.65+lag));
 const sweep=w*(.15*S(phase*.81-u*1.22+.68+lag*.8)+.04*S(phase*1.24-u*1.7));
 const sb=S(bend),cb=C(bend),ss=S(sweep),cs=C(sweep);
 const dx=x-.78,dy=y+.19,dz=az-.19;
 const yy=dy*cb+dz*sb,zz=-dy*sb+dz*cb;
 pectoralPose[0]=.78+dx*cs+zz*ss;pectoralPose[1]=-.19+yy;pectoralPose[2]=side*(.19-dx*ss+zz*cs);
 finOrientation.active=true;finOrientation.s=side;finOrientation.sb=sb;finOrientation.cb=cb;finOrientation.ss=ss;finOrientation.cs=cs;
 return pectoralPose;
}
function whale(){
 let k=R(),u=R(),a=R()*TAU,s=R()<.5?-1:1,p;
 if(k<.77)p=bodyPoint(u,a,k<.17?rand(.45,.98):rand(.98,1.035));
 else if(k<.87)p=finPoint(u,a,s,'tail');
 else if(k<.985)p=finPoint(u,a,s,'flipper');
 else p=finPoint(u,a,s,'dorsal');
 return p;
}
// One smoothly fused 3D skin, sampled from an implicit field offline. No separate
// outlined surfaces, no stroke overlays: every strand is a cluster of starlight.
let skin=null,skinPhase=null;
const skinCount=44000,volumeCount=2000;
function loadSkin(){
 if(skin)return;
 const raw=atob(window.ARCANA_WHALE_SKIN),bytes=new Uint8Array(raw.length);
 for(let i=0;i<raw.length;i++)bytes[i]=raw.charCodeAt(i);
 const view=new DataView(bytes.buffer),n=bytes.length/2;skin=new Float32Array(n);
 for(let i=0;i<n;i++){const k=i%10;skin[i]=view.getInt16(i*2,true)/(k<6?8192:k<9?255:1)}
 skinPhase=new Float32Array(n/10);for(let i=0;i<skinPhase.length;i++)skinPhase[i]=(i*2.3999632297)%TAU;
}
// Sapphire, turquoise, icy mint, violet and a restrained scattering of old gold.
const skinColors=['#4a91e9','#6bbaff','#69e2f2','#9cfaef','#d8ffff','#9c8bff','#bfa3ff','#ffe8a7','#ffbe73'].map(hex);
const fogColors=['#204fa1','#3078c9','#298bb4','#479ed0','#6659c7','#8c63c5'].map(hex);
// Precompute axial movement on a finely sampled spine. All surface and internal
// particles use the same deformation and camera. A point never detaches at a
// joint, even when the whale turns or flicks its tail.
const swimLUT=new Float32Array(513*4);
const frame={};
function prepareWhale(){
 const clock=orbitTime,phase=clock*1.27+.18*S(clock*.41),amp=.46*(.86+.14*S(clock*.37));
 for(let i=0;i<=512;i++){
  const x=-3.3+i*6/512,f=clamp((.38-x)/2.82,0,1),w=phase-f*1.34,slope=-amp/2.82*(2*f*S(w)-1.34*f*f*C(w)),bend=Math.atan(slope),k=i*4;
  swimLUT[k]=amp*f*f*S(w);swimLUT[k+1]=S(bend)*.85;swimLUT[k+2]=C(bend);swimLUT[k+3]=.32*S(phase-1.95);
 }
 const bank=.041*S(clock*.31),pitch=.039*S(phase+.70),angle=ry+S(spin*2)*.32;
 Object.assign(frame,{sb:S(bank),cb:C(bank),sp:S(pitch),cp:C(pitch),cy:C(angle),sy:S(angle),cx:C(rx),sx:S(rx),dx:.10*S(clock*.32),dy:.049*S(phase+.35)+.035*S(clock*.21),finPhase:clock*.95+.16*S(clock*.32),scale:whaleZoom(),ox:W*.5,oy:H*(immersion?.50:.41)});
}
const qp=new Float32Array(3);
function swimProject(x,y,z){
 const o=frame,p=pectoralMotion(x,y,z,o.finPhase);x=p[0];y=p[1];z=p[2];
 const j=clamp((x+3.3)*512/6,0,511.999),i=Math.floor(j)*4,f=j-Math.floor(j);
 const d=mix(swimLUT[i],swimLUT[i+4],f),sb=mix(swimLUT[i+1],swimLUT[i+5],f),cb=mix(swimLUT[i+2],swimLUT[i+6],f);
 x-=(y+.07)*sb;y=d+(y+.07)*cb-.07;
 const tw=clamp((-x-1.86)/.58,0,1),tailPitch=swimLUT[i+3]*tw,tx=x+2.42;
 x=-2.42+tx*C(tailPitch);y+=tx*S(tailPitch);
 let yy=y*o.cb-z*o.sb;z=y*o.sb+z*o.cb;y=yy;let xx=x*o.cp-y*o.sp;y=y*o.cp+x*o.sp+o.dy;x=xx+o.dx;
 xx=x*o.cy+z*o.sy;let zz=z*o.cy-x*o.sy;yy=y*o.cx-zz*o.sx;zz=y*o.sx+zz*o.cx;const perspective=7/(7-zz);
 qp[0]=o.ox+xx*o.scale*perspective;qp[1]=o.oy-yy*o.scale*perspective;qp[2]=perspective;return qp;
}
function whaleZoom(){return Math.min(W*(W<H?.137:.157),H*(immersion?.205:.18))*zoom;}
// The fog, filigree, and free dust share the same deformation, so joints
// do not tear or leave old lines behind as fins flex.
function whaleProject(p){return swimProject(p[0],p[1],p[2])}
function swimFront(nx,ny,nz){
 const f=finOrientation,o=frame;
 if(f.active){const localZ=nz*f.s,yy=ny*f.cb+localZ*f.sb,zz=-ny*f.sb+localZ*f.cb;
  const xx=nx*f.cs+zz*f.ss;nz=(-nx*f.ss+zz*f.cs)*f.s;nx=xx;ny=yy}
 return (nz*o.cy-nx*o.sy)*o.cx+ny*o.sx;
}
function drawWhaleMist(){
 loadSkin();prepareWhale();
 const last=(skinCount+volumeCount)*10,step=quality==='lite'?4:quality==='balanced'?2:1;
 const portrait=W<H,density=portrait?.55:1;
 for(let j=skinCount*10;j<last;j+=10*step){
  let q=swimProject(skin[j],skin[j+1],skin[j+2]),v=skin[j+8],ph=skinPhase[j/10],tw=.75+.25*S(t*.7+ph),col=fogColors[Math.min(5,Math.floor(v*6))];
  // Large, faint, non-flaring splats give the whale an inner, cloudy volume.
  let size=clamp(frame.scale*(.22+.29*(.5+.5*S(ph)))*q[2],9,100);
  add(q[0],q[1],size,col,(.035+.026*tw)*Math.sqrt(radiance)*density*(quality==='lite'?1.15:1),true);
 }
 const stride=quality==='lite'?38:quality==='balanced'?22:16;
 for(let i=0;i<skinCount;i+=stride){
  const j=i*10,x=skin[j],y=skin[j+1],z=skin[j+2],v=skin[j+8],q=swimProject(x,y,z),front=swimFront(skin[j+3],skin[j+4],skin[j+5]);
  const fin=clamp((Math.abs(z)-.42)/.52,0,1),rim=Math.pow(1-Math.abs(clamp(front,-1,1)),1.6),col=fogColors[Math.min(5,Math.floor(v*6))];
  let size=clamp(frame.scale*(.095+.075*(.5+.5*S(skinPhase[i]))+.095*fin)*q[2],6,58);
  add(q[0],q[1],size,col,(.024+.118*fin+.025*rim)*density*Math.sqrt(radiance),true);
 }
}
function drawWhaleParticles(){
 const o=frame,n=Math.floor((gl?({lite:12000,balanced:25400,high:33000})[quality]:({lite:5800,balanced:13800,high:18500})[quality])*(W<H?.78:1));
 const light=Math.sqrt(radiance),twClock=t*1.34,unit=clamp(Math.sqrt(o.scale/115),.59,1.8),density=W<H?.76:1;
 for(let i=0;i<n;i++){
  const j=i*10,x=skin[j],y=skin[j+1],z=skin[j+2],nx=skin[j+3],ny=skin[j+4],nz=skin[j+5],blue=skin[j+6],gold=skin[j+7],neb=skin[j+8],fil=skin[j+9]===1,ph=skinPhase[i];
  const q=swimProject(x,y,z),front=swimFront(nx,ny,nz),edge=Math.pow(1-Math.abs(clamp(front,-1,1)),2.4),face=front>0?1:.49;
  const tw=.5+.5*S(twClock*(.82+(i%9)*.071)+ph),spark=tw*tw*tw,patch=.70+.30*S(x*3.2+y*5.8+z*2.5+t*.3);
  const band=fil?Math.max(blue,gold):0;
  const hue=fil&&gold>Math.max(.33,blue*.70)?7+(i%5===0?1:0):fil&&blue>.30?2+(i%3):neb>.73?(i%6===0?6:5):neb>.30?2+(i%2):i%2;
  let col=skinColors[hue];if(i%107===0)col=skinColors[4];
  // Dense rim comes from grazing-angle stardust, never from an outline.
  const fin=clamp((Math.abs(z)-.44)/.50,0,1),rim=.22+.78*edge,alpha=clamp((.08+.13*face+.20*rim+.57*band+.35*fin)*(.56+.61*spark)*(.65+.35*patch)*light*density*(1+energy*.25),.025,.97);
  let size=(fil?1.65:1.50)+.45*edge+1.0*band+spark*.6+fin*.34;
  const jewel=i%101===0||i%37===0&&fil&&gold>.40;
  if(jewel)size+=2.0+3.0*spark;
  add(q[0],q[1],size*unit*q[2]*light,col,alpha,false,true);
  // A handful of pinprick stars flare momentarily within the hologram.
  if(i%127===0&&spark>.38){add(q[0],q[1],(8+spark*10)*unit,skinColors[4],(.14+.26*spark)*face*light);}
 }
}
const whaleGlints=Array.from({length:620},(_,i)=>{let p=whale(),a=rand(0,TAU),r=rand(.09,.78);return {p:[p[0]+C(a)*r,p[1]+S(a)*r,p[2]+normal()*.33],a,phase:rand(0,TAU),s:i<24?rand(6,12):rand(1.2,3.2),c:i%7===0?3:i%3}});
function drawWhaleGlints(pal){
 // A diffuse wake of stars, with no hard orbit lines.
 for(let k=0;k<4;k++)for(let i=0;i<85;i++){let v=i/84,a=v*TAU*.87+orbitTime*.23+k*1.57,rr=.12+v*.75,point=[-2.4-v*1.36,rr*S(a)*.71,rr*C(a)],q=whaleProject(point);add(q[0],q[1],1.2+1.2*(1-v),pal[k===2?3:0],(.16+.14*S(i*.83+t))*Math.pow(1-v,.7));}
 for(const s of whaleGlints){let p=s.p,q=whaleProject([p[0]+.075*S(t*.75+s.phase),p[1]+.087*C(t*.6+s.phase),p[2]+.05*S(t*.9+s.phase)]),tw=Math.pow(.5+.5*S(t*1.35+s.phase),3);
 add(q[0],q[1],s.s*(.75+.45*tw)*q[2]*radiance,pal[s.c],(.13+.66*tw)*radiance)}
 // Two tiny, understated eye stars on the visible side, not drawn ellipses.
 for(const s of [-1,1]){const visible=s*frame.cx*frame.cy;if(visible<.20)continue;const q=swimProject(1.38,.245,s*.40),size=clamp(frame.scale*.036,3,8);
  add(q[0],q[1],size*1.7,skinColors[2],.19*visible);add(q[0],q[1],size,skinColors[7],.93*visible)}
}
app.dataset.whaleRenderer=gl?'webgl-particles':'canvas-particles';

function blackhole(){
 let k=R(),a=R()*TAU;
 if(k<.67){let r=rand(.82,2.77),theta=a+r*.85+normal()*.1;return [r*C(theta),normal()*(.055+.07*r),r*S(theta)]}
 if(k<.92){let r=1.02+normal()*.065;return [C(a)*r,S(a)*r,normal()*.055]}
 let r=rand(1.15,2.65);return [C(a)*r,S(a)*r*.6,normal()*.57];
}

function target(m,i){
 let a=R()*TAU,b=R()*TAU,r=R(),x=0,y=0,z=0,kind=R();
 if(m===0){ // concentric seal with woven geometry, luminous gold script, and orbiting embers
  if(kind<.34){let rings=[1.24,1.4,1.63,2.02,2.19];let rr=rings[Math.floor(R()*rings.length)]+normal()*.018;x=C(a)*rr;y=S(a)*rr;z=normal()*.07}
  else if(kind<.62){let k=R()<.58?3:6;[x,y]=poly(k,1.38,R()<.5?PI/2:-PI/2,.015);z=normal()*.05}
  else if(kind<.82){let q=Math.floor(R()*36)*TAU/36,rr=1.82+normal()*.06;let u=R()<.5?normal()*.045:0;x=C(q)*rr-S(q)*u;y=S(q)*rr+C(q)*u;z=normal()*.07}
  else if(kind<.91){let rr=Math.pow(R(),1.8)*.65;x=C(a)*rr;y=S(a)*rr;z=normal()*.22}
  else {let rr=rand(2.2,2.85);x=C(a)*rr;y=S(a)*rr;z=normal()*.5}
 }else if(m===2||m===7){ // shell of flowing stardust, braided internal filaments
   let h=rand(-1,1),s=Math.sqrt(1-h*h),rr=1.62+normal()*.09;
   if(kind<.50){x=rr*s*C(a);y=rr*h;z=rr*s*S(a)}
   else if(kind<.78){let f=R()*TAU*2,j=Math.floor(R()*5),k=f*.65+j*TAU/5,rr=1.31+normal()*.14;x=rr*C(f)*C(k);y=rr*S(k);z=rr*S(f)*C(k)}
   else if(kind<.92){let rr=Math.pow(R(),1.5)*1.45;x=rr*s*C(a);y=rr*h;z=rr*s*S(a)}
   else{let rr=2.05+normal()*.1;x=rr*C(a);y=.62*S(a);z=rr*S(a)*.85;}
 }else if(m===3){ // luminous portal vortex, depth in the wake rather than a frame
   let theta=R()*TAU*3,j=Math.floor(R()*5);
   if(kind<.66){let rr=1.72+.24*S(a*3+j)+normal()*.14;x=C(a)*rr;y=S(a)*rr*1.16;z=normal()*.19+.16*S(a*4)}
   else if(kind<.92){let rr=rand(.45,2.1),a=theta+j*TAU/5+rr*2.2;x=C(a)*rr;y=S(a)*rr*1.17;z=-1.2*(1-rr/2.1)+normal()*.1}
   else {let rr=rand(1.9,2.8);x=C(a)*rr;y=S(a)*rr;z=normal()*.5}
 }else if(m===5){return whale();
 }else if(m===6){return blackhole();
 }else { // multi-arm tilted galaxy and star-forming clouds
   let rr=Math.pow(R(),.75)*2.4,j=Math.floor(R()*4),a=j*TAU/4+rr*1.9+normal()*(.48-.12*rr);
   if(kind<.81){x=C(a)*rr;z=S(a)*rr;y=normal()*(.13+.08*rr)}
   else if(kind<.94){let rr=Math.pow(R(),1.8)*.84;x=C(a)*rr;y=normal()*.35;z=S(a)*rr}
   else{x=C(a)*rr;y=normal()*.6;z=S(a)*rr;}
   let yy=y*.83-z*.55;z=y*.55+z*.83;y=yy;
 }
 return [x,y,z];
}
function amount(){return (gl?{lite:8500,balanced:17000,high:26000}:{lite:3300,balanced:7200,high:10500})[quality]}
function populate(){let n=amount();while(dots.length<n){let xyz=target(mode,dots.length),a=R()*TAU;dots.push({x:xyz[0],y:xyz[1],z:xyz[2],tx:xyz[0],ty:xyz[1],tz:xyz[2],phase:a,f:rand(.35,1.3),c:Math.floor(R()*4),s:R()<.018?rand(7.5,12):R()<.18?rand(3.7,6.4):rand(1.9,3.8),a:rand(.68,1),vx:0,vy:0})}dots.length=n}
function retarget(){for(let i=0;i<dots.length;i++){let d=dots[i],q=target(mode,i);d.tx=q[0];d.ty=q[1];d.tz=q[2]}morph=0}
function makeBackground(){stars.length=0;floor.length=0;const n=gl?1400:700;for(let i=0;i<n;i++)stars.push({x:R(),y:R(),p:R()*TAU,s:R()<.065?rand(7,14):rand(1.5,3.8),a:rand(.18,.76),c:R()<.65?0:2});for(let i=0;i<(gl?2800:1100);i++){let q=disk(5);floor.push({x:q[0],z:q[1],y:-2.4+normal()*.11,phase:R()*TAU,s:rand(1.5,4.2),a:rand(.14,.65),c:Math.floor(R()*4)})}}
function makeNodes(){nodes=[];linked=[];for(let i=0;i<16;i++){let a=i*2.39996,r=rand(.65,2.25);nodes.push({x:C(a)*r,y:S(a)*r*.58,z:rand(-.9,.9),p:0})}}
function project(x,y,z){const angle=ry+(mode===0||mode===3||mode===5||mode===6?S(spin*2)*.32:spin),cy=C(angle),sy=S(angle),cx=C(rx),sx=S(rx),xx=x*cy+z*sy,zz=z*cy-x*sy,yy=y*cx-zz*sx,zzz=y*sx+zz*cx, f=7/(7-zzz);const scale=mode===5?whaleZoom():Math.min(W*.17,H*(immersion?.19:.156))*zoom;return [W*.5+xx*scale*f,H*(immersion?.50:.41)-yy*scale*f,f]}
function resize(){W=app.clientWidth||innerWidth;H=app.clientHeight||innerHeight;dpr=Math.min(devicePixelRatio||1,quality==='lite'?1:quality==='high'?1.7:1.25);renderCanvas.width=Math.round(W*dpr);renderCanvas.height=Math.round(H*dpr);if(ctx)ctx.setTransform(dpr,0,0,dpr,0,0);trace.width=Math.round(W*dpr);trace.height=Math.round(H*dpr);pen.setTransform(dpr,0,0,dpr,0,0)}
function message(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,1900)}
function setAccent(color){accent=hex(color);accentMix=1}
function burst(x=W/2,y=H*.41,col=palettes[mode][0],power=1){const rgb=hex(col);for(let j=0;j<(gl?260:140)*power;j++){let a=R()*TAU,v=rand(24,280)*power;sparks.push({x,y,vx:C(a)*v,vy:S(a)*v,r:rand(2,7),life:rand(.5,1.8),max:1.8,c:rgb})}if(sparks.length>1250)sparks.splice(0,sparks.length-1250);energy=1}
function cast(i,x,y){let s=spells[i];setAccent(s[2]);burst(x,y,s[2]);message(s[0]);chime(270+i*110)}
function whaleSpark(x=W/2,y=H*(immersion?.50:.41)){burst(x,y,'#a4f5ee',.75);chime(360)}
function feed(){burst(W/2,H*(immersion?.5:.41),'#eeb66a',.65);energy=1.5;message('Energy absorbed');chime(210)}
function chooseElement(i){element=i;setAccent(elements[i][1]);burst(W/2,H*(immersion?.5:.41),elements[i][1],1.1);renderContext();message(elements[i][0]);chime(440+i*75)}
function awaken(){setAccent(aura[orbHue]);burst(W/2,H*(immersion?.5:.41),aura[orbHue],1.1);message('Aether awakened');chime(490)}
function openPortal(i){realm=i===undefined?(opened?(realm+1)%4:0):i;opened=true;setAccent(realms[realm][1]);burst(W/2,H*(immersion?.5:.41),realms[realm][1]);message(realms[realm][0]);renderContext();chime(340)}
function switchMode(n,quiet=false){mode=expanded.includes(n)?n:0;zoomTo=1;rxTo=mode===5?.58:0;ryTo=mode===5?-.27:0;spin=0;app.classList.toggle('whale-realm',mode===5);energy=.45;accent=null;accentMix=0;if(mode===7)setAccent(elements[element][1]);opened=false;page=0;turn=0;linked=[];retarget();makeNodes();$('heading').textContent=modes[mode].name;$('instruction').textContent=modes[mode].instruction;app.style.setProperty('--aura',wash[mode]);document.querySelectorAll('[data-mode]').forEach(b=>{let yes=+b.dataset.mode===mode;b.classList.toggle('selected',yes);b.setAttribute('aria-pressed',String(yes))});renderContext();if(!quiet){message(modes[mode].name);chime(260+mode*70)}}
function contextButton(label,fn,selected=false){for(let id of ['context','menuContext']){let b=document.createElement('button');b.textContent=label;b.onclick=()=>{fn();if(id==='menuContext')menu(false)};if(selected)b.classList.add('selected');$(id).appendChild(b)}}
function renderContext(){ $('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';$('context').replaceChildren();$('menuContext').replaceChildren();if(mode===0)spells.forEach((s,i)=>contextButton(s[1],()=>cast(i)));if(mode===5)contextButton('Release stardust',()=>whaleSpark());if(mode===6)contextButton('Feed energy',feed);if(mode===7)elements.forEach((e,i)=>contextButton(e[0],()=>chooseElement(i),i===element));if(mode===2){contextButton('Awaken',awaken);contextButton('Change aura',()=>{orbHue=(orbHue+1)%4;awaken()})}if(mode===3){realms.forEach((r,i)=>contextButton(r[0],()=>openPortal(i),opened&&realm===i));if(opened)contextButton('Close portal',()=>{opened=false;accentMix=0;renderContext()})}if(mode===4){contextButton('Clear constellation',()=>{linked=[];message('Constellation cleared')});contextButton(auto?'Pause orbit':'Resume orbit',()=>{auto=!auto;renderContext()})}}
function colorFor(d){return PAL[mode][d.c]}
function animate(now){requestAnimationFrame(animate);let dt=Math.min((now-prev)/1000||.016,.1);prev=now;t+=dt;if(auto)orbitTime+=dt;energy*=Math.exp(-dt*1.55);turn=Math.max(0,turn-dt*1.2);accentMix=Math.max(mode===3&&opened?.8:mode===7&&accent?1:mode===2&&accent?.44:0,accentMix-dt*.22);morph=Math.min(1,morph+dt*.62);zoom=mix(zoom,zoomTo,.09);rx=mix(rx,rxTo,.075);ry=mix(ry,ryTo,.075);if(auto&&pointers.size===0)spin+=dt*(mode===4?.085:.029);begin();if(mode===5)drawWhaleMist();
 const pal=mode===7?[hex(elements[element][1]),hex(elements[element][1]),[.94,.98,1],hex(elements[element][1])]:PAL[mode], strength=energy*.7, cx=W*.5,cy=H*(immersion?.5:.41);const sparkPal=pal.map(col=>accent&&accentMix>0?[mix(col[0],accent[0],accentMix*.72),mix(col[1],accent[1],accentMix*.72),mix(col[2],accent[2],accentMix*.72)]:col);
 for(let s of stars){let x=(((s.x+S(t*.035+s.p)*.013-(mode===5?orbitTime*.006:0))%1+1)%1)*W,y=((s.y+C(t*.023+s.p)*.014+1)%1)*H;if(mode===6&&Math.hypot(x-cx,y-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(x,y,s.s*radiance,pal[s.c],s.a*(.85+.4*S(t*s.s*.26+s.p)))}
 for(let p of floor){if(mode===5)continue;let q=project(p.x,p.y,p.z);if(mode===6&&Math.hypot(q[0]-cx,q[1]-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(q[0],q[1],p.s*q[2]*radiance,pal[p.c],p.a*(.85+.35*S(t+p.phase)))}
 const drift=mode===3?.065:mode===2?.075:.034, angle=orbitTime*(mode===3?.33:mode===4?.09:mode===0?.035:0);
 const ca=C(angle),sa=S(angle), touch=pointer&&pointers.size>0?pointer:null;
 if(mode!==5)for(let di=0;di<dots.length;di++){let d=dots[di];let spring=1-Math.exp(-dt*(4.5+4*morph));d.x=mix(d.x,d.tx,spring);d.y=mix(d.y,d.ty,spring);d.z=mix(d.z,d.tz,spring);
  let wave=S(t*d.f+d.phase),x=d.x+wave*drift,y=d.y+C(t*d.f*.73+d.phase)*drift,z=d.z+S(t*.65+d.phase)*drift;
  if(mode===0||mode===3){let xx=x*ca-y*sa;y=x*sa+y*ca;x=xx}
  if(mode===2||mode===7){let a=orbitTime*.10+d.c*.018,xx=x*C(a)-z*S(a);z=x*S(a)+z*C(a);x=xx;let scale=1+.035*S(t*1.6+d.phase)+strength*.16;x*=scale;y*=scale;z*=scale}
  if(mode===6){let rr=Math.hypot(x,z);if(Math.abs(y)<.28&&rr>.78){let a=orbitTime*(.29+1.05/(rr+.3)),xx=x*C(a)-z*S(a);z=x*S(a)+z*C(a);x=xx;let pull=1-strength*.22;x*=pull;z*=pull;}let yy=y*.8-z*.6;z=y*.6+z*.8;y=yy;}
  if(mode===7){let a=orbitTime*1.1+Math.atan2(z,x),f=element===0?.14:element===1?.075:element===2?.16:.06;let pulse=1+f*S(a*3+d.phase+t*2);x*=pulse;y*=pulse;z*=pulse;}
  if(mode===3&&opened){let rr=Math.hypot(x,y);if(rr<1.55){let a=angle*2.2+rr*1.1,xx=x*C(a)-y*S(a);y=x*S(a)+y*C(a);x=xx;z-=.6*(1-rr/1.55)}}
  if(mode===4){let xx=x*ca-z*sa;z=x*sa+z*ca;x=xx}
  let q=project(x,y,z),px=q[0],py=q[1];if(mode===6&&Math.hypot(px-cx,py-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.70)continue;if(touch){let dx=px-touch.x,dy=py-touch.y,ds=Math.hypot(dx,dy)||1,f=Math.exp(-ds*ds/(mode===2?12500:8000));let dir=mode===4||mode===6?-1:1;d.vx=mix(d.vx,dir*dx/ds*f*(42+strength*25),.15);d.vy=mix(d.vy,dir*dy/ds*f*(42+strength*25),.15)}else{d.vx*=.91;d.vy*=.91}
  px+=d.vx;py+=d.vy;
  let shimmer=.5+.5*S(d.phase+t*d.f*2.4),twinkle=shimmer*shimmer*shimmer;let alpha=d.a*(.78+.55*twinkle)*(0.78+q[2]*.25)*(1+strength*.48)*radiance,size=d.s*q[2]*(1.12+.34*twinkle+strength*.17)*radiance;
  let col=sparkPal[d.c];add(px,py,size,col,alpha);if(mode!==5&&d.s>8&&d.a>.75)add(px,py,size*(1.75+.5*twinkle),col,alpha*(.12+.20*twinkle));
 }
 if(mode===5){drawWhaleParticles();drawWhaleGlints(pal);}
 if(mode===4){for(const n of nodes){let q=project(n.x,n.y,n.z);n.p=q;let selected=linked.includes(n);add(q[0],q[1],selected?20:13,selected?pal[2]:pal[0],.95);add(q[0],q[1],selected?35:24,pal[2],.25)}}
 for(let j=sparks.length-1;j>=0;j--){let s=sparks[j];s.life-=dt;if(s.life<=0){sparks.splice(j,1);continue}s.x+=s.vx*dt;s.y+=s.vy*dt;s.vx*=.99;s.vy*=.99;s.vy-=dt*7;add(s.x,s.y,s.r,s.c,Math.min(1,s.life/s.max)*.86)}
 finish();pen.clearRect(0,0,W,H);if(mode===4&&linked.length>1){pen.beginPath();linked.forEach((n,i)=>i?pen.lineTo(n.p[0],n.p[1]):pen.moveTo(n.p[0],n.p[1]));pen.strokeStyle='#deb8729c';pen.lineWidth=1;pen.shadowColor='#ffc46c';pen.shadowBlur=8;pen.stroke();pen.shadowBlur=0}

}
let moved=false,pinched=false;
trace.addEventListener('pointerdown',e=>{trace.setPointerCapture(e.pointerId);pointer={x:e.clientX,y:e.clientY};pointers.set(e.pointerId,pointer);if(pointers.size===1){startPoint=pointer;moved=false;pinched=false}else if(pointers.size===2){let a=[...pointers.values()];pinch=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);pinched=true}});
trace.addEventListener('pointermove',e=>{if(!pointers.has(e.pointerId))return;let old=pointers.get(e.pointerId),p={x:e.clientX,y:e.clientY};pointer=p;pointers.set(e.pointerId,p);if(pointers.size===2){let a=[...pointers.values()],d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);if(pinch>0)zoomTo=clamp(zoomTo*d/pinch,.6,2.1);pinch=d;return}if(pinched)return;let dx=p.x-old.x,dy=p.y-old.y;if(startPoint&&Math.hypot(p.x-startPoint.x,p.y-startPoint.y)>14)moved=true;ryTo+=dx*.007;rxTo=clamp(rxTo+dy*.006,-1.2,1.2)});
function end(e){if(!pointers.has(e.pointerId))return;pointers.delete(e.pointerId);if(pointers.size)return;pointer=null;if(!pinched&&e.type!=='pointercancel'){if(!moved){if(mode===0)cast(3,e.clientX,e.clientY);if(mode===5)whaleSpark(e.clientX,e.clientY);if(mode===6)feed();if(mode===7)chooseElement(element);if(mode===2)awaken();if(mode===3)openPortal();if(mode===4){let best=null,min=75;for(let n of nodes){if(!n.p||typeof n.p==='number')continue;let d=Math.hypot(n.p[0]-e.clientX,n.p[1]-e.clientY);if(d<min){min=d;best=n}}if(best&&!linked.includes(best)){linked.push(best);burst(best.p[0],best.p[1],palettes[4][2],.35);message(linked.length+' stars linked')}else burst(e.clientX,e.clientY,palettes[4][0],.3)}}}startPoint=null;pinched=false}
trace.addEventListener('pointerup',end);trace.addEventListener('pointercancel',end);trace.addEventListener('wheel',e=>{e.preventDefault();zoomTo=clamp(zoomTo*Math.exp(-e.deltaY*.001),.6,2.1)},{passive:false});
function chime(f){if(muted)return;try{audioCtx??=new (window.AudioContext||window.webkitAudioContext)();if(audioCtx.state==='suspended')audioCtx.resume();let at=audioCtx.currentTime,n=audioCtx.createBuffer(1,Math.floor(audioCtx.sampleRate*.42),audioCtx.sampleRate),b=n.getChannelData(0);for(let j=0;j<b.length;j++){let t=j/b.length;b[j]=(R()*2-1)*Math.sin(t*PI)*Math.pow(1-t,2)}let src=audioCtx.createBufferSource(),filter=audioCtx.createBiquadFilter(),gain=audioCtx.createGain();src.buffer=n;filter.type='bandpass';filter.frequency.setValueAtTime(f*2,at);filter.frequency.exponentialRampToValueAtTime(f*4,at+.4);gain.gain.value=.22;src.connect(filter);filter.connect(gain);gain.connect(audioCtx.destination);src.start()}catch(_){}}
function toggleSound(){muted=!muted;$('sound').classList.toggle('active',!muted);$('sound').setAttribute('aria-label',muted?'Enable sound':'Mute sound');$('soundGlyph').textContent=muted?'♫':'♪';$('soundMenu').textContent=muted?'Enable sound':'Mute sound';if(!muted)chime(440);message(muted?'Sound off':'Sound on')}
function menu(show){$('menuPanel').hidden=!show;$('menu').setAttribute('aria-expanded',String(show))}
function nativeFS(){return document.fullscreenElement||document.webkitFullscreenElement}
function setImmersion(yes){immersion=yes;app.classList.toggle('immersive',yes);$('fullscreen').setAttribute('aria-label',yes?'Exit fullscreen':'Enter fullscreen');$('fullMenu').textContent=yes?'Exit fullscreen':'Enter fullscreen';menu(false);resize()}
function fullscreen(){if(immersion){let f=document.exitFullscreen||document.webkitExitFullscreen;if(nativeFS()&&f)try{Promise.resolve(f.call(document)).catch(()=>{})}catch(_){}setImmersion(false);return}setImmersion(true);let f=app.requestFullscreen||app.webkitRequestFullscreen;if(f)try{Promise.resolve(f.call(app)).catch(()=>message('Immersive view · native fullscreen unavailable'))}catch(_){message('Immersive view · native fullscreen unavailable')}}
function buildNavigation(){for(let id of ['modebar','menuModes'])$(id).replaceChildren();expanded.forEach(i=>{let m=modes[i];for(let [id,full] of [['modebar',false],['menuModes',true]]){let b=document.createElement('button');b.dataset.mode=i;b.setAttribute('aria-pressed','false');let s=document.createElement('span');s.className='glyph';s.textContent=m.glyph;b.append(s,document.createTextNode(full?' '+m.name:m.short));b.onclick=()=>{switchMode(i);menu(false)};$(id).appendChild(b)}});}
buildNavigation();
$('menu').onclick=()=>menu($('menuPanel').hidden);$('closeMenu').onclick=()=>menu(false);$('home').onclick=e=>{e.preventDefault();switchMode(0)};$('sound').onclick=toggleSound;$('soundMenu').onclick=toggleSound;$('fullscreen').onclick=fullscreen;$('fullMenu').onclick=fullscreen;$('reset').onclick=()=>{switchMode(mode,true);message('Realm restored');menu(false)};
document.querySelectorAll('[data-quality]').forEach(b=>b.onclick=()=>{quality=b.dataset.quality;document.querySelectorAll('[data-quality]').forEach(q=>q.classList.toggle('selected',q===b));populate();resize();message(quality+' quality')});
$('radiance').addEventListener('input',e=>{radiance=Number(e.target.value)/100;$('radianceValue').textContent=e.target.value+'%';app.style.setProperty('--radiance',radiance)});
$('rotate').onclick=()=>{auto=!auto;$('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';renderContext()};
['fullscreenchange','webkitfullscreenchange'].forEach(event=>document.addEventListener(event,()=>{if(!nativeFS()&&immersion)setImmersion(false)}));window.addEventListener('resize',resize);window.addEventListener('blur',()=>{pointers.clear();pointer=null;startPoint=null});window.addEventListener('keydown',e=>{if(e.key==='Escape'){if(!$('menuPanel').hidden)menu(false);else if(immersion)fullscreen()}if(/^[1-7]$/.test(e.key)){let m=expanded[+e.key-1];if(m!==undefined)switchMode(m)}});
canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();fallback();app.dataset.whaleRenderer='canvas-particles';populate();makeBackground();resize()});
populate();makeBackground();switchMode(0,true);for(const d of dots){d.x=d.tx;d.y=d.ty;d.z=d.tz;}morph=1;resize();requestAnimationFrame(animate);
})();

