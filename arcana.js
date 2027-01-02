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
 {name:'Elemental Orb',short:'Elements',glyph:'✺',instruction:'Choose an element. Tap to release its energy.'},
 {name:'Celestial Rays',short:'Rays',glyph:'⟡',instruction:'A shoal of starlight drifting through the cosmos.'}];
const expanded=[0,2,3,4,5,8,6,7];
let element=0;
const elements=[['Fire','#ff8b38'],['Water','#41d5ff'],['Lightning','#c0a9ff'],['Aether','#80ffd5']];
const palettes=[['#fadca6','#e8ad55','#fff8d9','#e8c58e'],['#ffab42','#ff642a','#fff1bc','#e64c28'],['#a5dfff','#a890fa','#ebfcff','#658cfd'],['#98ffd7','#4ec7a3','#f5f9cf','#7a9bf8'],['#99b9ff','#bca4fa','#ffdfad','#6b83be'],['#7af5f0','#6b94ff','#defff9','#ffdb9d'],['#ffb95f','#ed722d','#fff3c1','#d486f8'],['#ffac53','#ff7b43','#fff8dc','#fbc46d'],['#91c6ff','#829af7','#e3efff','#f8ddb0']];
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
 const b=frame.breachMotion,turn=frame.close?frame.turnEffort:0,steer=frame.close?frame.steer:0;
 const spread=b?(.14*b.crest-.23*b.dive+.09*b.launch):.19*side*steer*turn;
 const bend=w*((b?1.30:1+.34*turn)*(.245*S(phase-u*1.70+lag+side*.24*steer)+.075*S(phase*1.31-u*2.60+.65+lag))+spread);
 const sweep=w*((b?1.24:1+.35*turn)*(.15*S(phase*.81-u*1.22+.68+lag*.8)+.04*S(phase*1.24-u*1.7))+(b?.18*b.dive-.10*b.crest:.13*side*steer*turn)*u);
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
// A distinct moonlit violet-blue companion, with the same gold filigree.
const buddySkinColors=['#6988e9','#8f9df7','#9cb7ff','#b6c1ff','#e8eaff','#aa8fff','#d5adff','#ffe8b0','#ffc194'].map(hex);
const buddyFogColors=['#334b9c','#4659c5','#6279ce','#776bd2','#8c65c8','#a96fd3'].map(hex);
const buddyPal=['#a9b9ff','#a18cf6','#e5d7ff','#ffe0ab'].map(hex);
// Celestial Whale: a second, hands-free cinematic view. A shuffled deck of
// entrances, exits and depth profiles gives variety without repeating a cut.
// Every cut occurs beyond the frame, while visible passes are continuous.
let whaleView='interactive',cine=null,closeBuddy=null,entryBag=[],exitBag=[],styleBag=[],seaSpray=[],starWake=[],seaRipples=[];
const seaStars=Array.from({length:1750},(_,i)=>({x:R(),z:R(),j:normal(),phase:R()*TAU,size:rand(1.4,4.6),c:i%11===0?3:i%3}));
const cineStyles=['close','approach','retreat','drift','distant','head-on','breach'];
function shuffled(a){const b=a.slice();for(let i=b.length-1;i>0;i--){const j=Math.floor(R()*(i+1));[b[i],b[j]]=[b[j],b[i]]}return b}
function takeEdge(which,avoid=-1){
 let bag=which==='entry'?entryBag:exitBag;
 if(!bag.length){bag=shuffled([0,1,2,3]);if(which==='entry')entryBag=bag;else exitBag=bag}
 let i=bag.findIndex(e=>e!==avoid);
 if(i<0){ // Keep the remaining direction for the next pass; never enter and exit through the same edge.
  bag.push(...shuffled([0,1,2,3].filter(e=>e!==avoid)));i=bag.findIndex(e=>e!==avoid);
 }
 return bag.splice(i,1)[0];
}
function takeStyle(){
 if(!styleBag.length){styleBag=shuffled(cineStyles);if(cine&&styleBag[styleBag.length-1]===cine.shot.kind)[styleBag[0],styleBag[styleBag.length-1]]=[styleBag[styleBag.length-1],styleBag[0]]}
 return styleBag.pop();
}
const qX=a=>[S(a/2),0,0,C(a/2)],qY=a=>[0,S(a/2),0,C(a/2)],qZ=a=>[0,0,S(a/2),C(a/2)];
function quatMul(a,b){return [a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]]}
function quatSlerp(a,b,f){
 let d=a.reduce((v,x,i)=>v+x*b[i],0);if(d<0){b=b.map(x=>-x);d=-d}d=clamp(d,0,1);
 if(d>.9995){const q=a.map((x,i)=>mix(x,b[i],f)),l=Math.hypot(...q)||1;return q.map(x=>x/l)}
 const th=Math.acos(d),s=S(th),j=S((1-f)*th)/s,k=S(f*th)/s;return a.map((x,i)=>x*j+b[i]*k)
}
function quatMatrix(q){const [x,y,z,w]=q;return [1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w),2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w),2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]}
function manualWhaleQ(){return quatMul(qX(rx),qY(ry+S(spin*2)*.32))}
function whaleBaseScale(){return Math.min(W*(W<H?.137:.157),H*(immersion?.205:.18))}
function edgeMargin(scale){return 6.35*whaleBaseScale()*scale+100}
function edgePoint(edge,scale,along=rand(.17,.83)){
 const pad=edgeMargin(scale);return edge===0?[-pad/W,along]:edge===1?[1+pad/W,along]:edge===2?[along,-pad/H]:[along,1+pad/H]
}
function bezier2(p,u){
 const v=1-u;return [v*v*v*p[0][0]+3*v*v*u*p[1][0]+3*v*u*u*p[2][0]+u*u*u*p[3][0],v*v*v*p[0][1]+3*v*v*u*p[1][1]+3*v*u*u*p[2][1]+u*u*u*p[3][1]]
}
function tangent2(p,u){
 const v=1-u;return [3*v*v*(p[1][0]-p[0][0])+6*v*u*(p[2][0]-p[1][0])+3*u*u*(p[3][0]-p[2][0]),3*v*v*(p[1][1]-p[0][1])+6*v*u*(p[2][1]-p[1][1])+3*u*u*(p[3][1]-p[2][1])]
}
function shotDepth(s,u){
 const up=u<s.peakAt,h=up?s.peakAt:1-s.peakAt,v=clamp(up?u/h:(u-s.peakAt)/h,0,1);
 const a=Math.log(up?s.startScale:s.peak),b=Math.log(up?s.peak:s.endScale);
 return [Math.exp(mix(a,b,smooth01(v))),(b-a)*6*v*(1-v)/h]
}
const LENS_DISTANCE=8.6,NEAR_PLANE=.80;
function focalLength(){return whaleBaseScale()*LENS_DISTANCE}
function bezier3(p,u){
 const v=1-u;return [0,1,2].map(i=>v*v*v*p[0][i]+3*v*v*u*p[1][i]+3*v*u*u*p[2][i]+u*u*u*p[3][i]);
}
function tangent3(p,u){
 const v=1-u;return [0,1,2].map(i=>3*v*v*(p[1][i]-p[0][i])+6*v*u*(p[2][i]-p[1][i])+3*u*u*(p[3][i]-p[2][i]));
}
// Breach is a continuous swimming manoeuvre, not a rigid ballistic translation.
// The whale accelerates from below, releases into a curved leap, banks on the
// crest, then leads the dive with its head and swims away under the star sea.
// Non-uniform Hermite knots keep velocity continuous through all four phases.
const breachKeys=[
 [0,.035,1.55],[.17,.14,1.15],[.29,.28,.79],[.42,.405,.46],
 [.53,.52,.335],[.63,.64,.40],[.75,.77,.73],[.86,.86,1.13],[1,.965,1.63]
];
function breachTrack(u,k){
 let j=0;while(j<breachKeys.length-2&&u>breachKeys[j+1][0])j++;
 const a=breachKeys[j],b=breachKeys[j+1],l=breachKeys[Math.max(0,j-1)],r=breachKeys[Math.min(breachKeys.length-1,j+2)],h=b[0]-a[0],v=clamp((u-a[0])/h,0,1);
 const slope=(p,q)=>(q[k]-p[k])/(q[0]-p[0]);
 let m0=slope(l,b),m1=slope(a,r);
 if(k===2&&j===4)m0=0;
 if(k===2&&j===3)m1=0;
 const v2=v*v,v3=v2*v;
 return [(2*v3-3*v2+1)*a[k]+(v3-2*v2+v)*h*m0+(-2*v3+3*v2)*b[k]+(v3-v2)*h*m1,
 ((6*v2-6*v)*a[k]+(3*v2-4*v+1)*h*m0+(-6*v2+6*v)*b[k]+(3*v2-2*v)*h*m1)/h];
}
function breachMotion(u){
 const window=(a,b,c,d)=>smooth01((u-a)/(b-a))*(1-smooth01((u-c)/(d-c)));
 return {launch:window(.02,.18,.30,.43),crest:window(.31,.46,.59,.72),dive:window(.55,.70,.87,.98),
  flight:window(.26,.38,.68,.81),u};
}
// Camera-space trajectories share a fixed focal length. For side and diagonal
// passages, lift the art-directed framing curve into three dimensions using
// its depth profile, then derive heading from the actual spatial tangent.
function scenePose(s,u){
 const F=focalLength();
 if(s.kind==='head-on'){
  // A vertical wave in depth. The horizontal motion is a quarter phase
  // apart, so the whale shows a three-quarter view even at wave crests.
  // Ease forward progress in the near-middle section, allowing a
  // proper climbing/diving profile before the final sweep past the lens.
  const keys=[[0,s.far,-58],[.62,12,-22],[.82,7,-31],[1,-5.8,-93]];
  let k=u<.62?0:u<.82?1:2;
  const a=keys[k],b=keys[k+1],h=b[0]-a[0],v0=(u-a[0])/h,v2=v0*v0,v3=v2*v0;
  const d=(2*v3-3*v2+1)*a[1]+(v3-2*v2+v0)*h*a[2]+(-2*v3+3*v2)*b[1]+(v3-v2)*h*b[2];
  const dd=-((6*v2-6*v0)*a[1]+(3*v2-4*v0+1)*h*a[2]+(-6*v2+6*v0)*b[1]+(3*v2-2*v0)*h*b[2])/h;
  const theta=TAU*(s.cycles*(u-.75)+1),omega=TAU*s.cycles;
  const f=d-8.3,root=Math.sqrt(f*f+4),ref=8.3+(f+root)*.5,refPrime=-dd*(1+f/root)*.5;
  const sx=s.side*s.ampX*C(theta),sy=s.vertical*s.ampY*S(theta);
  const dx=-s.side*s.ampX*omega*S(theta),dy=s.vertical*s.ampY*omega*C(theta);
  // Final rising/falling sweep continues beside the lens, rather than
  // looking like a transparent sphere coming straight at the viewer.
  const v=Math.max(0,u-.75),exit=s.vertical*78*v*v,exitPrime=s.vertical*156*v;
  const cross=Math.max(0,u-.58),xSweep=-s.side*21*cross*cross,xSweepPrime=-s.side*42*cross;
  const world=[W/F*(sx*ref+xSweep),H/F*(sy*ref+exit),-d];
  const vel=[W/F*(dx*ref+sx*refPrime+xSweepPrime),H/F*(dy*ref+sy*refPrime+exitPrime),dd];
  return {world,vel,d,scale:LENS_DISTANCE/Math.max(d,2.9),rate:dd/Math.max(d,2.9),pos:[.5+world[0]*F/(Math.max(d,.8)*W),.5-world[1]*F/(Math.max(d,.8)*H)]};
 }
 if(s.kind==='breach'){
  const [px,dx]=breachTrack(u,1),[py,dy]=breachTrack(u,2);
  // Camera-relative size changes arise from real depth; turn a little across
  // the viewer during the lift and dive, never present a purely axial view.
  const d=s.depth-s.depthArc*S(PI*u)**2,dPrime=-s.depthArc*PI*S(TAU*u);
  const span=W<H?.82:1,xx=s.direction*(px-.5)*span,xxPrime=s.direction*dx*span;
  const x=xx*W*d/F,y=(.5-py)*H*d/F;
  const world=[x,y,-d],vel=[W/F*(xxPrime*d+xx*dPrime),H/F*(-dy*d+(.5-py)*dPrime),-dPrime];
  return {world,vel,d,scale:LENS_DISTANCE/d,rate:-dPrime/d,pos:[.5+x*F/(d*W),.5-y*F/(d*H)]};
 }
 const p=bezier2(s.points,u),dp=tangent2(s.points,u),[scale,rate]=shotDepth(s,u),d=LENS_DISTANCE/scale;
 const x=(p[0]-.5)*W*d/F,y=(.5-p[1])*H*d/F;
 return {world:[x,y,-d],vel:[W*d/F*dp[0]-x*rate,-H*d/F*dp[1]-y*rate,d*rate],d,scale,rate,pos:p};
}
function shotOrientation(s,u,pose){
 if(!pose||!pose.vel)pose=scenePose(s,u);
 const [x,y,z]=pose.vel,len=Math.hypot(x,y,z)||1,fx=x/len,fy=y/len,fz=z/len;
 const yaw=Math.atan2(-fz,fx),pitch=Math.atan2(fy,Math.hypot(fx,fz));
 // Small axial banking follows curvature; the breach adds a cresting roll.
 const b=s.kind==='breach'?breachMotion(u):null;
 const roll=b?s.rollSign*(.17*b.launch+1.02*b.crest-.27*b.dive):
   s.kind==='head-on'?s.side*.26*C(TAU*s.cycles*(u-.75)):.14*S(u*TAU+s.bankSeed)+.035*S(u*PI*3);
 return quatMul(quatMul(qY(yaw),qZ(pitch)),qX(roll));
}
function headOnShot(){
 const side=R()<.5?-1:1,vertical=R()<.5?-1:1;
 return {kind:'head-on',entry:'depth',exit:'camera',far:rand(39,50),
  side,vertical,cycles:rand(1.27,1.43),ampX:rand(.125,.165),ampY:rand(.205,.25),
  duration:rand(70,81),bankSeed:rand(0,TAU),rollSign:side};
}
function breachShot(){
 const right=R()<.5,depth=rand(12.0,13.1),depthArc=rand(1.15,1.65);
 return {kind:'breach',entry:3,exit:3,depth,depthArc,direction:right?1:-1,duration:rand(26,30),rollSign:right?1:-1};
}
function makeShot(first=false,forced=null){
 if(first){
  const q=manualWhaleQ(),m=quatMatrix(q),x=.5,y=immersion?.50:.41,scale=zoom;
  const fx=m[0],fy=-m[3],edge=Math.abs(fx)>=Math.abs(fy)?(fx>=0?1:0):(fy>=0?3:2);
  const endScale=rand(.31,.53),end=edgePoint(edge,endScale),dir=Math.hypot(fx,fy)||1;
  const p1=[x+fx/dir*.18,y+fy/dir*.18],p2=[mix(x,end[0],.60)+rand(-.09,.09),mix(y,end[1],.60)+rand(-.09,.09)];
  exitBag=shuffled([0,1,2,3].filter(e=>e!==edge));
  return {kind:'retreat',entry:null,exit:edge,points:[[x,y],p1,p2,end],startScale:scale,peak:Math.max(scale,rand(.93,1.09)),peakAt:.18,endScale,duration:rand(28,34),depthSide:-1,bankSeed:rand(0,TAU),first:true,initialQ:q};
 }
 const kind=forced||takeStyle();
 if(kind==='head-on')return headOnShot();
 if(kind==='breach')return breachShot();
 const entry=takeEdge('entry'),exit=takeEdge('exit',entry);let startScale,peak,endScale,peakAt;
 if(kind==='close'){startScale=rand(.42,.65);peak=rand(1.78,2.06);endScale=rand(.62,.87);peakAt=rand(.43,.57)}
 else if(kind==='approach'){startScale=rand(.18,.30);peak=rand(1.50,1.98);endScale=rand(.65,.89);peakAt=rand(.55,.68)}
 else if(kind==='retreat'){startScale=rand(.78,1.02);peak=rand(1.02,1.28);endScale=rand(.16,.31);peakAt=rand(.26,.39)}
 else if(kind==='distant'){startScale=rand(.2,.36);peak=rand(.39,.61);endScale=rand(.19,.33);peakAt=rand(.40,.65)}
 else{startScale=rand(.49,.69);peak=rand(.83,1.23);endScale=rand(.43,.72);peakAt=rand(.38,.63)}
 const p0=edgePoint(entry,startScale),p3=edgePoint(exit,endScale);
 let p1=[rand(.28,.72),rand(.27,.70)],p2=[rand(.29,.71),rand(.26,.70)];
 // Keep axial travel coherent across opposite edges, but curve across adjacent ones.
 if(entry<2&&exit<2){p1[0]=entry===0?.30:.70;p2[0]=entry===0?.70:.30}
 if(entry>=2&&exit>=2){p1[1]=entry===2?.30:.70;p2[1]=entry===2?.70:.30}
 return {kind,entry,exit,points:[p0,p1,p2,p3],startScale,peak,endScale,peakAt,duration:rand(54,68),depthSide:kind==='approach'?1:kind==='retreat'?-1:R()<.5?-1:1,bankSeed:rand(0,TAU)};
}
// Build a time map along the curve. Screen motion and camera zoom both consume
// time; give especially large, near-camera whales more time to glide.
// The map is sampled once per passage, not per particle or animation frame.
const PACE_STEPS=192;
function paceShot(s){
 if(s.kind==='breach')return s; // The stroke, banking and trajectory share authored phase time.
 const times=new Float64Array(PACE_STEPS+1);
 for(let i=0;i<PACE_STEPS;i++){
  const u=(i+.5)/PACE_STEPS,pose=scenePose(s,u);
  let travel=0,zoomTime=0;
  if(s.kind==='head-on'){
   // Soft approach: a slow exponential-looking growth from actual pinhole
   // geometry. Slow the near section, but do not linger with the tail clipped.
   const d=pose.d;
   zoomTime=d>3.2?Math.abs(pose.rate)/.080:0;
   const p0=scenePose(s,i/PACE_STEPS).pos,p1=scenePose(s,(i+1)/PACE_STEPS).pos;
   // Regulate the speed of the visible wave, without slowing the last
   // off-screen pass through the camera.
   travel=d>4.5?Math.hypot(p1[0]-p0[0],p1[1]-p0[1])*PACE_STEPS/.040:0;
  }else{
   const p=pose.pos,d=tangent2(s.points,u),scale=pose.scale;
   const outside=Math.max(0,-p[0],p[0]-1,-p[1],p[1]-1),inView=1-smooth01(outside/(.17+.25*scale));
   const near=smooth01((scale-.8)/1.3),limit=mix(.087,mix(.038,.024,near),inView);
   travel=Math.hypot(d[0],d[1])/limit;
   zoomTime=Math.abs(pose.rate)/mix(.17,.078,inView);
  }
  const startEase=s.first?1+.65*Math.exp(-u*12):1;
  const rollTime=s.kind==='breach'?(32+21*S(PI*u)**2):0;
  // Slow down before tight spatial turns so the head can lead the body,
  // rather than sliding sideways while a capped rotation catches up.
  const a=shotOrientation(s,i/PACE_STEPS),b=shotOrientation(s,(i+1)/PACE_STEPS);
  const angle=2*Math.acos(clamp(Math.abs(a.reduce((sum,x,j)=>sum+x*b[j],0)),0,1))*PACE_STEPS;
  const turnLimit=s.kind==='breach'?.30:mix(.24,.145,smooth01((pose.scale-.9)/1.3));
  const turnTime=angle/turnLimit;
  times[i+1]=times[i]+Math.max(s.duration,travel,zoomTime,rollTime,turnTime)*startEase/PACE_STEPS;
 }
 s.duration=times[PACE_STEPS];s.pace=times;return s;
}
function shotProgress(s,elapsed){
 const times=s.pace;if(!times)return clamp(elapsed/s.duration,0,1);
 if(elapsed<=0)return 0;if(elapsed>=s.duration)return 1;
 let lo=0,hi=PACE_STEPS;while(hi-lo>1){const mid=(lo+hi)>>1;if(times[mid]<=elapsed)lo=mid;else hi=mid}
 return (lo+(elapsed-times[lo])/(times[hi]-times[lo]))/PACE_STEPS;
}
function seaSurface(x){return .765+.014*S(x*TAU*2.1+orbitTime*.58)+.006*S(x*TAU*5-orbitTime*.77)}
function sprayStars(x,y,power=1){
 if(x<-.08||x>1.08)return;
 seaRipples.push({x,y,life:4.7,max:4.7,power});if(seaRipples.length>6)seaRipples.shift();
 const n=gl?250:155;for(let i=0;i<n;i++){
  const a=rand(-PI*.96,-PI*.04),v=rand(.045,.26)*power;
  seaSpray.push({x:x+normal()*.05,y:y+normal()*.013,vx:C(a)*v*H/W,vy:S(a)*v,life:rand(1.7,4.3),max:4.3,size:rand(1.5,6.8),col:i%9===0?3:i%3})
 }if(seaSpray.length>650)seaSpray.splice(0,seaSpray.length-650)
}
function beginCinema(){
 entryBag=shuffled([0,1,2,3]);exitBag=[];styleBag=shuffled(cineStyles.filter(k=>k!=='head-on'&&k!=='breach'));seaSpray=[];starWake=[];seaRipples=[];
 // Preview the revised breach after the opening retreat, then the direct
 // approach, followed by fresh shuffled decks indefinitely.
 styleBag.push('head-on','breach');
 const shot=paceShot(makeShot(true)),pose=scenePose(shot,0);
 cine={shot,elapsed:0,gap:0,q:manualWhaleQ(),world:pose.world,pos:pose.pos,scale:pose.scale,depth:pose.d,visible:true,seaAlpha:0,previousY:null,previousContacts:null,passCount:0,age:0,swimPhase:orbitTime*1.27+.18*S(orbitTime*.41),finPhase:orbitTime*.95+.16*S(orbitTime*.32),opacity:1,strokeForce:1,wakeClock:0,dt:0};
}
function updateCinema(dt){
 if(!cine)beginCinema();const c=cine;
 if(!auto)dt=0;c.dt=dt;
 c.age+=dt;
 const blend=smooth01(c.age/4.5),breaching=c.shot.kind==='breach';
 // Long, gentle power strokes alternating with relaxed gliding. A very
 // small modulation in forward speed links the locomotion to the flukes.
 const b=breaching?breachMotion(clamp(c.elapsed/c.shot.duration,0,1)):null;
 // The leap never freezes the spine. Strong initial strokes, a continuous
 // wave in flight, and a stronger recovery stroke after the head dives.
 c.swimPhase+=dt*mix(1.27,b?.83+.56*b.launch+.36*b.dive:.52,blend);
 c.finPhase+=dt*mix(.95,b?.68+.28*b.launch+.24*b.dive:.42,blend);
 const thrust=.5+.5*S(c.swimPhase-1.65);
 c.strokeForce=mix(c.strokeForce,b?.86+.33*b.launch+.28*b.dive+.18*thrust:.86+.19*thrust,1-Math.exp(-dt*(b?1.4:.9)));
 for(let i=seaRipples.length-1;i>=0;i--){seaRipples[i].life-=dt;if(seaRipples[i].life<=0)seaRipples.splice(i,1)}
 for(let i=seaSpray.length-1;i>=0;i--){const p=seaSpray[i];p.life-=dt;if(p.life<=0){seaSpray.splice(i,1);continue}p.x+=p.vx*dt;p.y+=p.vy*dt;p.vy+=.052*dt;p.vx*=Math.exp(-.21*dt)}
 for(let i=starWake.length-1;i>=0;i--){const p=starWake[i];p.life-=dt;if(p.life<=0){starWake.splice(i,1);continue}p.x+=p.vx*dt;p.y+=p.vy*dt;p.z+=p.vz*dt;}
 c.elapsed+=dt*(breaching?1:.96+.075*thrust);let s=c.shot;
 if(c.elapsed>s.duration){
  c.visible=false;c.seaAlpha=0;
  if(c.elapsed<s.duration+c.gap)return;
  c.shot=s=paceShot(makeShot());c.elapsed=0;c.gap=rand(.65,1.3);c.passCount++;c.previousY=null;c.previousContacts=null;c.seaDripClock=0;
  c.q=shotOrientation(s,0,scenePose(s,0));
 }
 const u=shotProgress(s,c.elapsed),pose=scenePose(s,u),{pos,scale,world,d}=pose,target=shotOrientation(s,u,pose);
 c.breachMotion=s.kind==='breach'?breachMotion(u):null;
 const response=1-Math.exp(-dt*(s.kind==='breach'?3.2:1.35));
 const angle=2*Math.acos(clamp(Math.abs(c.q.reduce((sum,x,i)=>sum+x*target[i],0)),0,1));
 const maxTurn=s.kind==='breach'?.78:mix(.30,.18,smooth01((scale-.9)/1.3));
 c.q=quatSlerp(c.q,target,Math.min(response,maxTurn*dt/Math.max(.000001,angle)));if(s.first&&u<.045)c.q=quatSlerp(s.initialQ,c.q,smooth01(u/.045));
 c.pos=pos;c.world=world;c.depth=d;c.scale=scale;c.matrix=quatMatrix(c.q);
 // Fade an approaching silhouette from distant dark space; real distance,
 // not an arbitrary 2-D size animation, creates its final expansion.
 c.opacity=s.kind==='head-on'?clamp(.025+1.015*smooth01((u-.018)/.59),.025,1.04):clamp(Math.pow(scale,.57),.32,1.04);
 const pad=edgeMargin(scale)+35;
 c.visible=s.kind==='head-on'?d>-4.1:(d>NEAR_PLANE&&pos[0]*W>-pad&&pos[0]*W<W+pad&&pos[1]*H>-pad&&pos[1]*H<H+pad);
 c.seaAlpha=s.kind==='breach'?smooth01(u/.075)*smooth01((1-u)/.095):0;

 c.previousY=pos[1];const route=(s.entry===null?'center':s.entry)+'-'+s.exit;if(app.dataset.whalePass!==s.kind)app.dataset.whalePass=s.kind;if(app.dataset.whaleRoute!==route)app.dataset.whaleRoute=route;
}
function drawStarSea(){
 const a=cine?.seaAlpha||0;
 if(a>.015){
  const colors=PAL[5],n=gl?seaStars.length:850;
  for(let i=0;i<n;i++){
   const p=seaStars[i],wave=.018*S(p.x*TAU*2.1+orbitTime*.58+p.z*3.6)+.007*S(p.x*TAU*5-orbitTime*.77);
   const y=.765+wave+(p.z-.27)*.24+p.j*.018,x=((p.x+orbitTime*.012*(.35+p.z))%1+1)%1,tw=.5+.5*S(t*1.5+p.phase);
   const crest=Math.exp(-Math.pow((y-seaSurface(x))/.036,2)),intensity=a*(.43+.48*tw)*(1-p.z*.42)*(.88+crest*.92);
   add(x*W,y*H,p.size*(.8+.7*p.z)*radiance,colors[p.c],intensity);
   if(i%19===0)add(x*W,y*H,p.size*4.1,colors[p.c],intensity*.10,true)
  }
 }
 for(const r of seaRipples){
  const f=r.life/r.max,age=1-f,rx=(.014+.19*age)*r.power,ry=(.008+.045*age)*r.power;
  for(let i=0;i<84;i++){
   const theta=i/84*TAU,xx=r.x+C(theta)*rx,yy=r.y+S(theta)*ry;
   add(xx*W,yy*H,1.4+1.2*(i%7===0),PAL[5][i%7===0?3:0],f*f*.60);
  }
 }
 for(const p of seaSpray){const f=clamp(p.life/p.max,0,1),col=PAL[5][p.col];add(p.x*W,p.y*H,p.size*(.7+f*.6),col,f*.95);if(p.size>5.5)add(p.x*W,p.y*H,p.size*2.6,col,f*.19)}
}
// Close Encounter: open-space flybys from a stationary observer. The whale
// swims out of view, turns in the distance, and returns on continuous curves.
// The observer never chases the animal or treats the screen as a boundary.
const closeStyles=['close-pass','playful-circle','overhead-glide','curious-approach','gentle-roll','return-loop'];
const unit3=a=>{const l=Math.hypot(...a)||1;return a.map(x=>x/l)};
const add3=(a,b,k=1)=>a.map((x,i)=>x+b[i]*k);
const dot3=(a,b)=>a.reduce((v,x,i)=>v+x*b[i],0);
const cross3=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const CLOSE_ARC=96;
const qNorm=q=>{const l=Math.hypot(...q)||1;return q.map(x=>x/l)};
function qSwing(a,b){
 const d=clamp(dot3(a,b),-1,1);
 if(d<-.9999){const axis=unit3(cross3(a,Math.abs(a[1])<.9?[0,1,0]:[0,0,1]));return [...axis,0]}
 return qNorm([...cross3(a,b),1+d]);
}
function qLimited(q,limit){
 const a=2*Math.acos(clamp(Math.abs(q[3]),0,1));
 return a>limit?quatSlerp([0,0,0,1],q,limit/a):q;
}
// Only the near plane constrains the depth of Bézier control points.
// There are no lateral walls; a turn can continue beyond any screen edge.
function closeDepthHandle(point,dir,length){
 const d=-point[2];
 if(dir[2]>0)return Math.max(.10,Math.min(length,(d-2.86)/dir[2]));
 return length;
}
function closeSegment(a,b,va,vb,ha,hb,kind,u0=0,u1=1,rollSign=1){
 ha=closeDepthHandle(a,va,ha);hb=closeDepthHandle(b,vb.map(v=>-v),hb);
 const p=[a,add3(a,va,ha),add3(b,vb,-hb),b],arc=new Float32Array(CLOSE_ARC+1);
 let prev=a;for(let i=1;i<=CLOSE_ARC;i++){const q=bezier3(p,i/CLOSE_ARC);arc[i]=arc[i-1]+Math.hypot(q[0]-prev[0],q[1]-prev[1],q[2]-prev[2]);prev=q}
 return {p,arc,length:arc[CLOSE_ARC],kind,u0,u1,rollSign};
}
function closeArcU(seg,d){
 const a=seg.arc;if(d<=0)return 0;if(d>=seg.length)return 1;
 let lo=0,hi=CLOSE_ARC;while(hi-lo>1){let mid=(lo+hi)>>1;if(a[mid]<=d)lo=mid;else hi=mid}
 return (lo+(d-a[lo])/Math.max(.000001,a[hi]-a[lo]))/CLOSE_ARC;
}
function closePathTangent(c,offset){
 // Query past and future along travelled arc length. The rostrum leads
 // into upcoming bends, while the peduncle follows the previous track.
 let seg=c.seg,d=c.arcPos+offset;
 if(d<0){for(let i=c.history.length-1;i>=0&&d<0;i--){seg=c.history[i];d+=seg.length}}
 else if(d>seg.length){for(let i=0;i<c.queue.length&&d>seg.length;i++){d-=seg.length;seg=c.queue[i]}}
 return unit3(tangent3(seg.p,closeArcU(seg,d)));
}
function closeCurve(seg,u){
 const world=bezier3(seg.p,u),vel=tangent3(seg.p,u),p=seg.p;
 const acc=[0,1,2].map(i=>6*((1-u)*(p[2][i]-2*p[1][i]+p[0][i])+u*(p[3][i]-2*p[2][i]+p[1][i])));
 const d=-world[2],F=focalLength(),pos=[.5+world[0]*F/(d*W),.5-world[1]*F/(d*H)];
 const l=Math.hypot(...vel)||1,forward=vel.map(v=>v/l),a=add3(acc,forward,-dot3(acc,forward)).map(v=>v/(l*l));
 return {world,vel,forward,curvature:a,d,pos,scale:LENS_DISTANCE/d,length:l};
}
const closeDistance=(a,b)=>Math.hypot(...a.map((v,i)=>v-b[i]));
const closeHeading=(angle,slope)=>unit3([C(angle),S(angle),slope]);
function closeNextKind(c){
 if(!c.deck.length){c.deck=shuffled(closeStyles);if(c.deck[c.deck.length-1]===c.lastStyle)[c.deck[0],c.deck[c.deck.length-1]]=[c.deck[c.deck.length-1],c.deck[0]]}
 return c.lastStyle=c.deck.pop();
}
// Each flyby is a spatial arc through the observer's neighbourhood.
// The broad return is OUTSIDE the view, not a reversal at its edge.
// Direction, inclination, approach depth and radius vary from pass to pass.
function closeQueuePass(c){
 const previousStyle=c.lastStyle,kind=closeNextKind(c),sign=R()<.5?-1:1,rollSign=R()<.5?-1:1;
 const a=c.gate,heading=c.heading,outAngle=heading+rand(-.23,.23),lane=c.buddy?rand(1.55,2.05):0;
 const arc=sign*(R()<.18?rand(1.55,2.10):rand(.68,1.35)),inAngle=outAngle+arc;
 const outR=rand(5.15,6.15),inR=rand(4.90,5.80),outerR=Math.max(outR,inR)+rand(.95,1.75);
 const outD=rand(4.0,4.85)+lane,inD=rand(4.20,5.25)+lane,outerD=rand(5.5,7.1)+lane;
 const midAngle=outAngle+arc*.5;
 const exit=[outR*C(outAngle),outR*S(outAngle),-outD],
       apex=[outerR*C(midAngle),outerR*S(midAngle),-outerD],
       entry=[inR*C(inAngle),inR*S(inAngle),-inD];
 const outTan=closeHeading(outAngle+sign*.20,-.28);
 const turnTan=closeHeading(midAngle+sign*PI/2,rand(-.10,.10));
 const inTan=closeHeading(inAngle+PI+sign*.16,.30);
 // The next pass may be from any direction, sometimes almost grazing
 // the lens. Its nearest point is offset from the actual optical axis.
 let near=rand(3.04,3.48),offset=rand(-.37,.62);
 if(kind==='curious-approach'){near=rand(3.02,3.25);offset=rand(-.16,.30)}
 if(kind==='overhead-glide'){near=rand(3.50,4.10);offset=rand(.20,.80)}
 if(kind==='gentle-roll'){near=rand(3.25,3.82);offset=rand(-.52,.48)}
 if(kind==='playful-circle'){near=rand(3.75,4.55);offset=rand(-.85,.85)}
 if(kind==='return-loop'){near=rand(4.25,5.25);offset=rand(-.85,.85)}
 const nextHeading=inAngle+PI+rand(-.34,.34);
 if(c.buddy)offset+=(offset<0?-1:1)*.40;
 const end=[offset*C(nextHeading+PI/2),offset*S(nextHeading+PI/2),-(near+lane)];
 const endTan=closeHeading(nextHeading,rand(-.04,.03));
 const push=(a,b,va,vb,type,u0,u1,hf,stage)=>{
  const h=closeDistance(a,b)*hf;
  const segment=closeSegment(a,b,va,vb,h,h,type,u0,u1,rollSign);segment.stage=stage;c.queue.push(segment);
 };
 push(a,exit,c.endTangent,outTan,previousStyle,.55,1,.36,0);
 push(exit,apex,outTan,turnTan,'return-loop',0,.5,.47,1);
 push(apex,entry,turnTan,inTan,'return-loop',.5,1,.47,2);
 push(entry,end,inTan,endTan,kind,0,.55,.36,3);
 c.heading=nextHeading;c.endTangent=endTan;c.gate=end;
}
function closeCamera(c,p,dt){
 // A fixed lens: we let the whale leave completely, instead of moving
 // the world to keep it centred. The star field remains a stable reference.
 return {world:p.world,pos:p.pos};
}
function closeBank(seg,u,pose,m){
 const phase=mix(seg.u0,seg.u1,u),swell=S(PI*phase)**2;
 const sideTurn=dot3(pose.curvature,[m[2],m[5],m[8]]);
 let roll=clamp(-sideTurn*.85,-.36,.36);
 if(seg.kind==='gentle-roll')roll+=seg.rollSign*.84*swell;
 else if(seg.kind==='overhead-glide')roll+=seg.rollSign*.32*swell;
 else if(seg.kind==='curious-approach')roll+=seg.rollSign*.20*swell;
 else if(seg.kind==='playful-circle')roll+=seg.rollSign*.26*swell;
 return clamp(roll,-1.03,1.03);
}
function transportClose(c,pose,seg,u,dt){
 // Rotation-minimising transport: no Euler yaw/pitch discontinuity at
 // vertical headings. Correct world-up slowly, only when well-conditioned.
 let q=c.transportQ,m=quatMatrix(q),f=[m[0],m[3],m[6]];
 q=qNorm(quatMul(qLimited(qSwing(f,pose.forward),mix(.30,.80,c.offscreen||0)*dt),q));
 m=quatMatrix(q);f=[m[0],m[3],m[6]];
 const up=[m[1],m[4],m[7]],h=Math.hypot(f[0],f[2]);
 if(h>.18){
  const ideal=unit3(add3([0,1,0],f,-f[1]));
  const angle=Math.atan2(dot3(cross3(up,ideal),f),dot3(up,ideal));
  q=qNorm(quatMul(q,qX(clamp(angle*.20,-.08,.08)*smooth01((h-.18)/.55)*dt)));
 }
 c.transportQ=q;m=quatMatrix(q);
 const target=closeBank(seg,u,pose,m),old=c.closeRoll;
 c.closeRoll+=clamp((target-old)*(1-Math.exp(-dt*1.00)),-.15*dt,.15*dt);
 const dv=dt>0?(c.closeRoll-old)/dt:0;
 c.rollVelocity=mix(c.rollVelocity,dv,1-Math.exp(-dt*1.3));
 c.q=qNorm(quatMul(q,qX(c.closeRoll)));
 c.matrix=quatMatrix(c.q);
}
function makeCloseWhale(previous=null,buddy=false){
 const retain=!buddy&&previous&&previous.visible&&previous.depth>4.7&&previous.depth<12&&previous.pos[0]>.12&&previous.pos[0]<.88&&previous.pos[1]>.12&&previous.pos[1]<.88;
 const q=retain?previous.q:buddy?quatMul(qZ(rand(0,TAU)),qY(rand(-.24,.24))):manualWhaleQ(),m=quatMatrix(q),d=retain?previous.depth:buddy?9.8:clamp(LENS_DISTANCE/zoom,4.5,14),F=focalLength();
 const world=retain?previous.world.slice():[0,(.5-(immersion?.50:.41))*H*d/F,-d],side=m[0]>=0?1:-1;
 const forward=[m[0],m[3],m[6]];
 const dir=unit3([forward[0]+side*.18,forward[1]*.8,clamp(forward[2],-.55,.55)]);
 const heading=Math.atan2(dir[1],dir[0]),firstAngle=heading+rand(-.27,.27);
 const firstD=Math.min(d,rand(3.22,3.52)+(buddy?1.8:0)),firstLen=rand(1.1,1.9);
 const gate=[world[0]*.20+firstLen*C(firstAngle),world[1]*.20+firstLen*S(firstAngle),-firstD];
 const tangent=closeHeading(firstAngle,0),distance=closeDistance(world,gate);
 const first=closeSegment(world,gate,dir,tangent,Math.max(.3,distance*.32),Math.max(.3,distance*.32),'close-pass',0,.55);first.stage=4;
 const c={buddy,bodySize:buddy?.87:1,duetTempo:1,shot:{kind:'close-pass'},seg:first,queue:[],history:[],arcPos:0,gate,heading:firstAngle,endTangent:tangent,deck:shuffled(closeStyles.filter(k=>k!=='gentle-roll')),lastStyle:'close-pass',u:0,age:retain?previous.age:0,q,world,spaceWorld:world.slice(),camera:[0,0],offscreen:0,depth:d,scale:LENS_DISTANCE/d,pos:[.5+world[0]*F/(d*W),.5-world[1]*F/(d*H)],matrix:m,visible:true,seaAlpha:0,swimPhase:retain?previous.swimPhase:orbitTime*1.27+.18*S(orbitTime*.41)+(buddy?rand(0,TAU):0),finPhase:retain?previous.finPhase:orbitTime*.95+.16*S(orbitTime*.32)+(buddy?rand(0,TAU):0),opacity:1,strokeForce:1,wakeClock:0,dt:0,closeSpeed:.24,closeSide:0,closeLift:0,closeRoll:0,rollVelocity:0,turnEffort:0,transportQ:q,first:true,initialQ:q};
 c.deck=c.deck.filter(k=>k!=='overhead-glide'&&k!=='curious-approach');c.deck.push('overhead-glide','gentle-roll','curious-approach');
 closeQueuePass(c);
 return c;
}
// Initial hand-off: the companion starts midway through its own departure,
// not as a clone of the foreground animal. No mid-voyage teleport occurs.
function beginCloseCinema(previous=null){
 seaSpray=[];starWake=[];seaRipples=[];
 cine=makeCloseWhale(previous,false);closeBuddy=makeCloseWhale(null,true);
 const b=closeBuddy;b.history.push(b.seg);b.seg=b.queue.shift();b.arcPos=b.seg.length*.88;b.u=closeArcU(b.seg,b.arcPos);
 const p=closeCurve(b.seg,b.u);b.world=p.world;b.spaceWorld=p.world;b.pos=p.pos;b.depth=p.d;b.scale=p.scale;
 b.pathForward=p.forward;b.transportQ=qSwing([1,0,0],p.forward);b.q=b.transportQ;b.matrix=quatMatrix(b.q);
 b.age=12;b.closeSpeed=.38;b.shot.kind=b.seg.kind;b.first=false;
}
// A soft phase offset spaces the flybys while leaving each animal on
// its own random route. Correct the rhythm mainly during unseen travel.
function closePhase(c){
 const stage=c.seg.stage??4,u=c.arcPos/Math.max(.001,c.seg.length);
 return stage===0?.36*u:stage===1?.36+.14*u:stage===2?.50+.14*u:stage===3?.64+.36*u:.78+.22*u;
}
function closeApproxPresence(c){
 const f=c.pathForward||[c.matrix[0],c.matrix[3],c.matrix[6]],F=focalLength(),size=c.bodySize||1,w=c.world;
 for(let i=0;i<=8;i++){
  const x=(-2.95+i*.67)*size,depth=-w[2]-x*f[2];
  if(depth<=1.05)continue;
  const factor=F/depth,px=W*.5+(w[0]+x*f[0])*factor,py=H*.5-(w[1]+x*f[1])*factor;
  const r=factor*size*(i<2?.61:i>6?.39:.63);
  if(px+r>=0&&px-r<=W&&py+r>=0&&py-r<=H)return true;
 }
 return false;
}
function advanceCloseWhale(c,dt,pace=1){
 c.dt=dt;c.age+=dt;
 const blend=smooth01(c.age/4.5);
 c.swimPhase+=dt*mix(1.27,.68+.18*c.turnEffort,blend);c.finPhase+=dt*mix(.95,.56+.18*c.turnEffort,blend);
 const thrust=.5+.5*S(c.swimPhase-1.65);
 c.strokeForce=mix(c.strokeForce,.95+.25*thrust+.27*c.turnEffort,1-Math.exp(-dt*.9));

 let seg=c.seg,u=c.u,p=closeCurve(seg,u),f=p.forward,F=focalLength(),d=p.d;
 // Slow, cinematic speed while any portion may be visible. Only when
 // completely out of view does the animal travel a bit quicker, naturally
 // shortening the invisible return without a cut, teleport, or zoom.
 const turnRate=Math.hypot(...p.curvature),near=smooth01((6-d)/3.1);
 const spanX=2.65*Math.abs(f[0])+1.25,spanY=2.65*Math.abs(f[1])+1.25;
 const outside=Math.max(Math.abs(p.world[0])-W*d/(2*F)-spanX,Math.abs(p.world[1])-H*d/(2*F)-spanY);
 const away=smooth01(outside/.85);c.offscreen=mix(c.offscreen,away,1-Math.exp(-dt*1.3));
 const visibleLimit=mix(.40,.265,near),speed=mix(visibleLimit,1.22,c.offscreen);
 const baseSpeed=Math.min(speed,mix(mix(.078,.055,near),.21,c.offscreen)*d/Math.max(.001,Math.abs(f[2])),mix(.19,.60,c.offscreen)/Math.max(.001,turnRate))*(.92+.10*thrust);
 const targetSpeed=baseSpeed*mix(clamp(pace,.72,1.22),clamp(pace,.50,1.58),c.offscreen);
 c.closeSpeed=mix(c.closeSpeed,targetSpeed,1-Math.exp(-dt*1.15));
 // Advance the actual arc length rather than a changing spline parameter.
 // Keep nearby previous/next tracks available to every body section.
 c.arcPos+=c.closeSpeed*dt;
 while(c.arcPos>seg.length){
  c.arcPos-=seg.length;c.history.push(seg);if(c.history.length>5)c.history.shift();
  if(!c.queue.length)closeQueuePass(c);seg=c.queue.shift();c.first=false;
 }
 c.seg=seg;c.u=closeArcU(seg,c.arcPos);
 if(c.queue.length<2)closeQueuePass(c);
 p=closeCurve(seg,c.u);
 transportClose(c,p,seg,c.u,dt);
 const m=c.matrix;
 c.turnEffort=mix(c.turnEffort,smooth01((Math.hypot(...p.curvature)-.045)/.33),1-Math.exp(-dt*1.25));
 c.closeSide=mix(c.closeSide,clamp(dot3(p.curvature,[m[2],m[5],m[8]])*2.8,-1,1),1-Math.exp(-dt*1.2));
 c.closeLift=mix(c.closeLift,clamp(dot3(p.curvature,[m[1],m[4],m[7]])*2.8,-1,1),1-Math.exp(-dt*1.2));
 c.pathForward=p.forward;
 const framed=closeCamera(c,p,dt);
 c.spaceWorld=p.world;c.world=framed.world;c.pos=framed.pos;c.depth=p.d;c.scale=p.scale;c.opacity=clamp(Math.pow(p.scale,.38),.65,1.04);
 c.shot.kind=seg.kind;c.visible=p.d>NEAR_PLANE&&c.pos[0]*W>-edgeMargin(p.scale)&&c.pos[0]*W<W+edgeMargin(p.scale)&&c.pos[1]*H>-edgeMargin(p.scale)&&c.pos[1]*H<H+edgeMargin(p.scale);
 c.breachMotion=null;
}
function updateCloseCinema(dt){
 if(!cine?.seg||!closeBuddy?.seg)beginCloseCinema();
 if(!auto)dt=0;
 for(let i=starWake.length-1;i>=0;i--){const p=starWake[i];p.life-=dt;if(p.life<=0){starWake.splice(i,1);continue}p.x+=p.vx*dt;p.y+=p.vy*dt;p.z+=p.vz*dt}
 const primary=cine,b=closeBuddy;
 const error=((closePhase(b)-closePhase(primary)-.5+1.5)%1)-.5;
 let target=clamp(1-error*2.8,.54,1.56);
 // If two distant turns happen to coincide, favour whichever is already
 // entering again. The visible swim keeps its relaxed speed.
 const bothAway=!closeApproxPresence(primary)&&!closeApproxPresence(b);
 let mainPace=1;
 if(bothAway){
  if(closePhase(b)>=closePhase(primary))target=Math.max(target,1.5);
  else mainPace=1.35;
 }
 b.duetTempo=mix(b.duetTempo,target,1-Math.exp(-dt*.36));
 advanceCloseWhale(primary,dt,mainPace);advanceCloseWhale(b,dt,b.duetTempo);
 if(app.dataset.whalePass!==primary.shot.kind)app.dataset.whalePass=primary.shot.kind;
 if(app.dataset.whaleRoute!=='whale-duet')app.dataset.whaleRoute='whale-duet';
}
function setWhaleView(view){
 if(mode!==5||whaleView===view)return;
 const previous=whaleView!=='interactive'?cine:null;
 whaleView=view;auto=true;pointers.clear();pointer=null;startPoint=null;
 if(view==='free'){closeBuddy=null;beginCinema();}else if(view==='close')beginCloseCinema(previous);else{cine=null;closeBuddy=null;seaSpray=[];starWake=[];seaRipples=[];delete app.dataset.whalePass;delete app.dataset.whaleRoute}
 app.classList.toggle('free-swim',view!=='interactive');app.dataset.whaleView=view;
 $('instruction').textContent=view==='close'?'Two whales drifting through the stars.':view==='free'?'A quiet voyage through the stars.':'Drag to orbit. Tap to scatter stardust.';
 renderContext();
}

// Precompute axial movement on a finely sampled spine. All surface and internal
// particles use the same deformation and camera. A point never detaches at a
// joint, even when the whale turns or flicks its tail.
const swimLUT=new Float32Array(513*4),swimTwist=new Float32Array(513*2);
// 81 articulated cross-sections, each with a centre and orthonormal frame.
// Skin, fin roots, fog and sparkles all use the same transported skeleton.
const CLOSE_RINGS=80,CLOSE_HALF=3.7,CLOSE_STEP=CLOSE_HALF*2/CLOSE_RINGS;
const closeSpine=new Float32Array((CLOSE_RINGS+1)*12),closeBasis=new Float32Array(9);
const spinePose={sb:0,cb:1,st:0,ct:1};
function prepareCloseSpine(c){
 const center=c.pathForward||unit3(tangent3(c.seg.p,c.u)),blend=smooth01(c.age/4.0);
 // Integrate the tangents along the spine at fixed spacing; this preserves
 // body length even on a tight turn, rather than stretching a quadratic bend.
 for(let i=0;i<=CLOSE_RINGS;i++){
  const x=(i-CLOSE_RINGS/2)*CLOSE_STEP,offset=x*.92;
  const tangent=closePathTangent(c,offset*(c.bodySize||1)),delta=qLimited(qSwing(center,tangent),.70);
  const swing=quatSlerp([0,0,0,1],delta,blend*.88);
  // Roll travels from head/shoulders toward the flukes, so the body doesn't
  // roll all at once around a single root. Small flexible tail torsion remains.
  const lag=clamp(c.rollVelocity*x/Math.max(.20,c.closeSpeed)*.64,-.48,.48)*blend;
  const twist=.06*S(c.swimPhase*.83-x*.85)*smooth01((1-x)/4.2)*c.turnEffort;
  const q=quatMul(quatMul(swing,c.q),qX(lag+twist)),m=quatMatrix(q),k=i*12;
  closeSpine[k+3]=m[0];closeSpine[k+4]=m[1];closeSpine[k+5]=m[2];
  closeSpine[k+6]=m[3];closeSpine[k+7]=m[4];closeSpine[k+8]=m[5];
  closeSpine[k+9]=m[6];closeSpine[k+10]=m[7];closeSpine[k+11]=m[8];
 }
 const mid=CLOSE_RINGS/2;
 closeSpine[mid*12]=closeSpine[mid*12+1]=closeSpine[mid*12+2]=0;
 for(const dir of [-1,1])for(let i=mid+dir;i>=0&&i<=CLOSE_RINGS;i+=dir){
  const k=i*12,prev=(i-dir)*12,f=dir*CLOSE_STEP*.5;
  closeSpine[k]=closeSpine[prev]+(closeSpine[prev+3]+closeSpine[k+3])*f;
  closeSpine[k+1]=closeSpine[prev+1]+(closeSpine[prev+6]+closeSpine[k+6])*f;
  closeSpine[k+2]=closeSpine[prev+2]+(closeSpine[prev+9]+closeSpine[k+9])*f;
 }
}
const frame={};
function prepareWhale(c=cine){
 const clock=orbitTime,cinematic=whaleView!=='interactive'&&c!==null,close=whaleView==='close'&&cinematic;
 const phase=cinematic?c.swimPhase:clock*1.27+.18*S(clock*.41),amp=.46*(.86+.14*S(clock*.37)),blend=cinematic?smooth01(c.age/3.5):0;
 const bm=cinematic?c.breachMotion:null;
 if(close)prepareCloseSpine(c);
 const breathing=.91+.09*S(phase*.28),broad=.80*breathing*(cinematic?c.strokeForce:1);
 for(let i=0;i<=512;i++){
  const x=-3.3+i*6/512,f=clamp((.38-x)/2.82,0,1),w=phase-f*1.34,k=i*4;
  let dis=amp*f*f*S(w),slope=-amp/2.82*(2*f*S(w)-1.34*f*f*C(w)),pitch=.32*S(phase-1.95),twist=0;
  if(cinematic){
   // A continuous cetacean spine wave, very small at the rostrum,
   // progressively broader through the ribs and peduncle. Up/down thrust
   // is dominant; the tiny longitudinal twist adds softness, not a fishlike wag.
   const u=clamp((2.6-x)/5.9,0,1),env=.045+broad*Math.pow(u,1.72),lag=phase-2.25*u;
   const wide=env*S(lag),wideSlope=-(broad*1.72*Math.pow(u,.72)*S(lag)-2.25*env*C(lag))/5.9;
   dis=mix(dis,wide,blend);slope=mix(slope,wideSlope,blend);
   pitch=mix(pitch,.20*S(phase-2.75),blend);twist=blend*(.018+.075*u)*S(phase*.78-u*1.7);
   if(bm){
    // A coherent arch runs through the whole spine. As the nose turns down,
    // the middle and flukes lag before following; no independent rigid fins.
    const center=x-.18,arch=.105*bm.launch-.18*bm.crest-.12*bm.dive;
    const tail=Math.max(0,-x-.55),nose=Math.max(0,x-.35);
    const tip=.032*bm.launch-.070*bm.dive;
    dis+=.5*arch*center*center+tip*nose*nose+.026*bm.crest*tail*tail;
    slope+=arch*center+2*tip*nose-.052*bm.crest*tail;
    pitch+=.16*S(phase-2.50)*(bm.launch+bm.flight+bm.dive);
    twist+=.12*bm.crest*u*S(phase*.65-u*2.1);
   }
  }
  if(close){
   // Breathing undulation continues through the chest during a bank;
   // preserve powerful vertical fluke strokes instead of side-to-side wagging.
   const travel=(2.65-x)/5.95,wave=phase-travel*2.45;
   const lift=.095*c.turnEffort*S(wave);
   dis+=lift;slope+=.095*c.turnEffort*2.45/5.95*C(wave);
   pitch+=.09*c.turnEffort*S(phase-2.1);
  }
  const bend=Math.atan(slope);
  swimLUT[k]=dis;swimLUT[k+1]=S(bend)*.85;swimLUT[k+2]=C(bend);swimLUT[k+3]=pitch;swimTwist[i*2]=S(twist);swimTwist[i*2+1]=C(twist);
 }
 const bank=cinematic?.028*S(phase*.39):.041*S(clock*.31),pitch=cinematic?.046*S(phase+.70):.039*S(phase+.70),angle=ry+S(spin*2)*.32;
 Object.assign(frame,{bodySize:c?.bodySize||1,sb:S(bank),cb:C(bank),sp:S(pitch),cp:C(pitch),cy:C(angle),sy:S(angle),cx:C(rx),sx:S(rx),dx:cinematic?.035*S(phase*.38):.10*S(clock*.32),dy:cinematic?.034*S(phase+.35)+.027*S(phase*.34):.049*S(phase+.35)+.035*S(clock*.21),finPhase:cinematic?c.finPhase:clock*.95+.16*S(clock*.32),scale:cinematic?whaleBaseScale()*c.scale*(c.bodySize||1):whaleZoom(),ox:cinematic?c.pos[0]*W:W*.5,oy:cinematic?c.pos[1]*H:H*(immersion?.50:.41),cinematic,close,turnEffort:close?c.turnEffort:0,steer:close?c.closeSide:0,matrix:cinematic?c.matrix:null,distance:cinematic?Math.max(c.depth,2.9):7,lens:cinematic?focalLength():0,world:cinematic?c.world:null,axial:cinematic?smooth01((Math.abs(c.matrix[6])-.70)/.30)*(close?.78:1):0,breach:cinematic&&c.shot.kind==='breach',breachMotion:bm,opacity:cinematic?c.opacity:1});
}
const qp=new Float32Array(4),projectedWorld=new Float64Array(3);
function swimProject(x,y,z){
 const o=frame,p=pectoralMotion(x,y,z,o.finPhase);x=p[0];y=p[1];z=p[2];
 const j=clamp((x+3.3)*512/6,0,511.999),i=Math.floor(j)*4,f=j-Math.floor(j);
 const d=mix(swimLUT[i],swimLUT[i+4],f),sb=mix(swimLUT[i+1],swimLUT[i+5],f),cb=mix(swimLUT[i+2],swimLUT[i+6],f);
 if(o.cinematic){
  const k=i/2,st=mix(swimTwist[k],swimTwist[k+2],f),ct=mix(swimTwist[k+1],swimTwist[k+3],f),yy=(y+.07)*ct-z*st;
  z=(y+.07)*st+z*ct;y=yy-.07;
  spinePose.sb=sb;spinePose.cb=cb;spinePose.st=st;spinePose.ct=ct;
 }
 x-=(y+.07)*sb;y=d+(y+.07)*cb-.07;
 const tw=clamp((-x-1.86)/.58,0,1),tailPitch=swimLUT[i+3]*tw,tx=x+2.42;
 x=-2.42+tx*C(tailPitch);y+=tx*S(tailPitch);
 let yy=y*o.cb-z*o.sb;z=y*o.sb+z*o.cb;y=yy;let xx=x*o.cp-y*o.sp;y=y*o.cp+x*o.sp+o.dy;x=xx+o.dx;
 let zz;if(o.close){
  const j=clamp((x+CLOSE_HALF)/CLOSE_STEP,0,CLOSE_RINGS-.0001),k=Math.floor(j)*12,f=j-Math.floor(j);
  const extra=x-clamp(x,-CLOSE_HALF,CLOSE_HALF);
  // Interpolate the shared articulated section; normals use this same basis.
  for(let n=0;n<9;n++)closeBasis[n]=mix(closeSpine[k+3+n],closeSpine[k+15+n],f);
  xx=mix(closeSpine[k],closeSpine[k+12],f)+closeBasis[0]*extra+closeBasis[1]*y+closeBasis[2]*z;
  yy=mix(closeSpine[k+1],closeSpine[k+13],f)+closeBasis[3]*extra+closeBasis[4]*y+closeBasis[5]*z;
  zz=mix(closeSpine[k+2],closeSpine[k+14],f)+closeBasis[6]*extra+closeBasis[7]*y+closeBasis[8]*z;
 }else if(o.cinematic){const m=o.matrix;xx=m[0]*x+m[1]*y+m[2]*z;yy=m[3]*x+m[4]*y+m[5]*z;zz=m[6]*x+m[7]*y+m[8]*z}else{xx=x*o.cy+z*o.sy;zz=z*o.cy-x*o.sy;yy=y*o.cx-zz*o.sx;zz=y*o.sx+zz*o.cx}if(o.cinematic){
  const bs=o.bodySize||1,wx=o.world[0]+xx*bs,wy=o.world[1]+yy*bs,wz=o.world[2]+zz*bs,dist=-wz;
  projectedWorld[0]=wx;projectedWorld[1]=wy;projectedWorld[2]=wz;
  if(dist<=NEAR_PLANE){qp[0]=qp[1]=-1e8;qp[2]=0;qp[3]=0;return qp;}
  const perspective=o.lens/dist;
  qp[0]=W*.5+wx*perspective;qp[1]=H*.5-wy*perspective;
  // Clamp only the sparkle footprint, not geometric projection. Gradually
  // fade each individual point before it crosses the lens.
  qp[2]=clamp(o.distance/dist,.12,2.3);qp[3]=smooth01((dist-NEAR_PLANE)/.72);
  if(o.breach){
   const water=seaSurface(qp[0]/W),submerged=smooth01((qp[1]/H-water+.012)/.13);
   qp[3]*=1-.83*submerged;
  }
  return qp;
 }
 const perspective=o.distance/(o.distance-zz);
 qp[0]=o.ox+xx*o.scale*perspective;qp[1]=o.oy-yy*o.scale*perspective;qp[2]=perspective;qp[3]=1;return qp;
}
function whaleZoom(){return whaleBaseScale()*zoom;}
// The fog, filigree, and free dust share the same deformation, so joints
// do not tear or leave old lines behind as fins flex.
function whaleProject(p){return swimProject(p[0],p[1],p[2])}
function swimFront(nx,ny,nz){
 const f=finOrientation,o=frame;
 if(f.active){const localZ=nz*f.s,yy=ny*f.cb+localZ*f.sb,zz=-ny*f.sb+localZ*f.cb;
  const xx=nx*f.cs+zz*f.ss;nz=(-nx*f.ss+zz*f.cs)*f.s;nx=xx;ny=yy}
 if(o.cinematic){
  const p=spinePose,yy=ny*p.ct-nz*p.st; nz=ny*p.st+nz*p.ct;ny=yy;
  const xx=nx*p.cb-ny*p.sb;ny=nx*p.sb+ny*p.cb;nx=xx;
  const m=o.close?closeBasis:o.matrix,wx=m[0]*nx+m[1]*ny+m[2]*nz,wy=m[3]*nx+m[4]*ny+m[5]*nz,wz=m[6]*nx+m[7]*ny+m[8]*nz;
  const px=projectedWorld[0],py=projectedWorld[1],pz=projectedWorld[2],d=Math.hypot(px,py,pz)||1;
  return -(wx*px+wy*py+wz*pz)/d;
 }
 return (nz*o.cy-nx*o.sy)*o.cx+ny*o.sx;
}
function emitStarWake(c=cine){if(!c||!c.dt||!c.visible||c.shot.kind==='breach')return;
 c.wakeClock+=c.dt;if(c.wakeClock<.19)return;c.wakeClock%=.19;
 const q=swimProject(-2.60,-.015,rand(-.24,.24));
 if(q[3]<=.01||q[0]<-45||q[0]>W+45||q[1]<-45||q[1]>H+45)return;
 for(let i=0;i<3;i++){
  const life=rand(5.0,9.5);
  starWake.push({x:projectedWorld[0]+(c.camera?.[0]||0)+normal()*.12,y:projectedWorld[1]+(c.camera?.[1]||0)+normal()*.12,z:projectedWorld[2]+normal()*.12,vx:normal()*.018,vy:normal()*.018,vz:normal()*.016,life,max:life,size:rand(1.1,3.3),buddy:!!c.buddy,col:i===0?3:i%3});
 }
 if(starWake.length>240)starWake.splice(0,starWake.length-240);
}
function drawStarWake(){
 const F=focalLength();
 for(const p of starWake){
  const d=-p.z;if(d<=NEAR_PLANE)continue;
  const f=p.life/p.max,a=.45*f*f*smooth01((d-NEAR_PLANE)/.72),scale=F/d;
  add(W*.5+(p.x-(cine?.camera?.[0]||0))*scale,H*.5-(p.y-(cine?.camera?.[1]||0))*scale,p.size*clamp(Math.sqrt(scale/120),.46,1.8),(p.buddy?buddyPal:PAL[5])[p.col],a);
 }
}
function breachSurfaceContacts(){
 const c=cine;if(!c?.breachMotion||!c.dt)return;
 // Follow the actual bent, flipper-flexing skin rather than the previous
 // rigid head/tail estimates. Sparkling water peels from the moving shape.
 const points=[[2.32,.56,0],[.70,-.18,.63],[-.64,-.13,0],[-2.88,.05,.70]];
 const contacts=points.map(p=>{const q=swimProject(...p);return [q[0]/W,q[1]/H]});
 if(c.previousContacts)contacts.forEach((p,i)=>{
  const prev=c.previousContacts[i],surf=seaSurface(p[0]),prevSurf=seaSurface(prev[0]);
  const up=prev[1]>=prevSurf&&p[1]<surf,down=prev[1]<=prevSurf&&p[1]>surf;
  if((up||down)&&c.breachMotion.u>.08&&c.breachMotion.u<.93){
   const power=i===0?(up?.95:1.20):i===3?(up?.97:.80):.43;
   sprayStars(p[0],surf,power);
  }
 });
 c.previousContacts=contacts;
 c.seaDripClock=(c.seaDripClock||0)+c.dt;
 if(c.seaDripClock>.09){
  c.seaDripClock%=.09;
  contacts.forEach((p,i)=>{
   const surf=seaSurface(p[0]),h=surf-p[1];
   if(p[0]<0||p[0]>1||h<-.018||h>.42||c.breachMotion.u>.81)return;
   const fade=1-smooth01(h/.42),count=Math.ceil(4*fade);
   for(let n=0;n<count;n++){
    const life=rand(.9,2.0);
    seaSpray.push({x:p[0]+normal()*.009,y:p[1]+normal()*.009,vx:normal()*.021*H/W,vy:rand(-.025,.015),life,max:life,size:rand(1.1,3.3),col:n%3});
   }
  });
  if(seaSpray.length>650)seaSpray.splice(0,seaSpray.length-650);
 }
}
function drawWhaleMist(c=cine,budget=1,prepared=false){
 loadSkin();if(!prepared)prepareWhale(c);if(frame.breach)breachSurfaceContacts();
 const last=(skinCount+volumeCount)*10,step=Math.max(1,Math.round((quality==='lite'?4:quality==='balanced'?2:1)/budget)),fogPalette=c?.buddy?buddyFogColors:fogColors;
 const portrait=W<H,density=(portrait?.55:1)*frame.opacity*mix(1,.24,frame.axial);
 for(let j=skinCount*10;j<last;j+=10*step){
  let q=swimProject(skin[j],skin[j+1],skin[j+2]),v=skin[j+8],ph=skinPhase[j/10],tw=.75+.25*S(t*.7+ph),col=fogPalette[Math.min(5,Math.floor(v*6))];
  // Large, faint, non-flaring splats give the whale an inner, cloudy volume.
  let size=clamp(frame.scale*(.22+.29*(.5+.5*S(ph)))*q[2],9,100);
  add(q[0],q[1],size,col,(.035+.026*tw)*Math.sqrt(radiance)*density*(quality==='lite'?1.15:1)*q[3],true);
 }
 const stride=Math.max(1,Math.round((quality==='lite'?38:quality==='balanced'?22:16)/budget));
 for(let i=0;i<skinCount;i+=stride){
  const j=i*10,x=skin[j],y=skin[j+1],z=skin[j+2],v=skin[j+8],q=swimProject(x,y,z),front=swimFront(skin[j+3],skin[j+4],skin[j+5]);
  const fin=clamp((Math.abs(z)-.42)/.52,0,1),rim=Math.pow(1-Math.abs(clamp(front,-1,1)),1.6),col=fogPalette[Math.min(5,Math.floor(v*6))];
  let size=clamp(frame.scale*(.095+.075*(.5+.5*S(skinPhase[i]))+.095*fin)*q[2],6,58);
  add(q[0],q[1],size,col,(.024+.118*fin+.025*rim)*density*Math.sqrt(radiance)*q[3],true);
 }
}
function drawWhaleParticles(c=cine,budget=1){
 const o=frame,n=Math.floor((gl?({lite:12000,balanced:25400,high:33000})[quality]:({lite:5800,balanced:13800,high:18500})[quality])*(W<H?.78:1)*(o.cinematic?clamp(.52+.48*c.scale,.56,1):1)*budget);
 const colors=c?.buddy?buddySkinColors:skinColors,light=Math.sqrt(radiance),twClock=t*1.34,unit=clamp(Math.sqrt(o.scale/115),o.cinematic?.34:.59,1.8)*(1+.12*(1-budget)),density=(W<H?.76:1)*o.opacity*mix(1,.46,o.axial)*Math.min(1.19,1/Math.sqrt(budget));
 for(let i=0;i<n;i++){
  const j=i*10,x=skin[j],y=skin[j+1],z=skin[j+2],nx=skin[j+3],ny=skin[j+4],nz=skin[j+5],blue=skin[j+6],gold=skin[j+7],neb=skin[j+8],fil=skin[j+9]===1,ph=skinPhase[i];
  const q=swimProject(x,y,z);if(q[3]<.006||q[0]<-60||q[0]>W+60||q[1]<-60||q[1]>H+60)continue;const front=swimFront(nx,ny,nz),edge=Math.pow(1-Math.abs(clamp(front,-1,1)),2.4),face=front>0?1:mix(.49,.22,o.axial);
  const tw=.5+.5*S(twClock*(.82+(i%9)*.071)+ph),spark=tw*tw*tw,patch=.70+.30*S(x*3.2+y*5.8+z*2.5+t*.3);
  const band=fil?Math.max(blue,gold):0;
  const hue=fil&&gold>Math.max(.33,blue*.70)?7+(i%5===0?1:0):fil&&blue>.30?2+(i%3):neb>.73?(i%6===0?6:5):neb>.30?2+(i%2):i%2;
  let col=colors[hue];if(i%107===0)col=colors[4];
  // Dense rim comes from grazing-angle stardust, never from an outline.
  const fin=clamp((Math.abs(z)-.44)/.50,0,1),rim=.22+.78*edge,alpha=clamp((.08+.13*face+.20*rim+.57*band+.35*fin)*(.56+.61*spark)*(.65+.35*patch)*light*density*(1+energy*.25),o.cinematic?.025*o.opacity*mix(1,.38,o.axial):.025,.97);
  let size=(fil?1.65:1.50)+.45*edge+1.0*band+spark*.6+fin*.34;
  const jewel=i%101===0||i%37===0&&fil&&gold>.40;
  if(jewel)size+=2.0+3.0*spark;
  add(q[0],q[1],size*unit*q[2]*light,col,alpha*q[3]*mix(1,.57+.43*smooth01(((o.matrix&&o.matrix[6]<0?-x:x)+1.8)/3.6),o.axial),false,true);
  // A handful of pinprick stars flare momentarily within the hologram.
  if(i%127===0&&spark>.38){add(q[0],q[1],(8+spark*10)*unit,colors[4],(.14+.26*spark)*face*light*q[3]*mix(1,.30,o.axial)*o.opacity);}
 }
}
const whaleGlints=Array.from({length:620},(_,i)=>{let p=whale(),a=rand(0,TAU),r=rand(.09,.78);return {p:[p[0]+C(a)*r,p[1]+S(a)*r,p[2]+normal()*.33],a,phase:rand(0,TAU),s:i<24?rand(6,12):rand(1.2,3.2),c:i%7===0?3:i%3}});
function drawWhaleGlints(pal,c=cine,budget=1){
 const colors=c?.buddy?buddySkinColors:skinColors,step=Math.max(1,Math.round(1/budget));
 // A diffuse wake of stars, with no hard orbit lines.
 for(let k=0;k<4;k++)for(let i=0;i<85;i+=step){let v=i/84,a=v*TAU*.87+orbitTime*.23+k*1.57,rr=.12+v*.75,point=[-2.4-v*1.36,rr*S(a)*.71,rr*C(a)],q=whaleProject(point);add(q[0],q[1],1.2+1.2*(1-v),pal[k===2?3:0],(.16+.14*S(i*.83+t))*Math.pow(1-v,.7)*frame.opacity*q[3]);}
 for(let j=0;j<whaleGlints.length;j+=step){let s=whaleGlints[j],p=s.p,q=whaleProject([p[0]+.075*S(t*.75+s.phase),p[1]+.087*C(t*.6+s.phase),p[2]+.05*S(t*.9+s.phase)]),tw=Math.pow(.5+.5*S(t*1.35+s.phase),3);
 add(q[0],q[1],s.s*(.75+.45*tw)*q[2]*radiance,pal[s.c],(.13+.66*tw)*radiance*frame.opacity*q[3])}
 // Two tiny, understated eye stars on the visible side, not drawn ellipses.
 for(const s of [-1,1]){const visible=s*(frame.cinematic?frame.matrix[8]:frame.cx*frame.cy);if(visible<.20)continue;const q=swimProject(1.38,.245,s*.40),size=clamp(frame.scale*.036,3,8);
  add(q[0],q[1],size*1.7,colors[2],.19*visible*q[3]*frame.opacity);add(q[0],q[1],size,colors[7],.93*visible*q[3]*frame.opacity)}
}
const duetProbes=[];
for(let i=0;i<=18;i++)for(let a=0;a<6;a++)duetProbes.push(bodyPoint(i/18,a*TAU/6));
for(const type of ['tail','flipper','dorsal'])for(const side of [-1,1])for(let i=0;i<=6;i++)for(let a=0;a<4;a++)duetProbes.push(finPoint(i/6,a*PI/2,side,type));
function duetBounds(c){
 if(!c?.visible)return null;
 prepareWhale(c);
 let l=Infinity,r=-Infinity,top=Infinity,bottom=-Infinity;
 for(const p of duetProbes){const q=swimProject(...p);if(q[3]<.001)continue;l=Math.min(l,q[0]);r=Math.max(r,q[0]);top=Math.min(top,q[1]);bottom=Math.max(bottom,q[1])}
 if(r<-65||l>W+65||bottom<-65||top>H+65)return null;
 const area=Math.max(0,Math.min(W,r+30)-Math.max(0,l-30))*Math.max(0,Math.min(H,bottom+30)-Math.max(0,top-30))/(W*H);
 return {c,area};
}
function drawWhaleDuet(pal){
 const whales=[duetBounds(cine),duetBounds(closeBuddy)].filter(Boolean);
 if(!whales.length)return;
 loadSkin();
 // Allocate the SAME total particle budget between the visible whales.
 // A tiny distant companion does not steal detail from the close hero.
 let primaryShare=1;
 if(whales.length===2){
  const a=Math.sqrt(Math.max(.006,whales[0].area)),b=Math.sqrt(Math.max(.006,whales[1].area))*.90;
  primaryShare=clamp(a/(a+b),.15,.85);
  cine.renderShare=mix(cine.renderShare??.84,primaryShare,1-Math.exp(-Math.max(.016,cine.dt)*2.2));primaryShare=cine.renderShare;
 }else if(cine)cine.renderShare=whales[0].c===cine?1:0;
 whales.sort((a,b)=>b.c.depth-a.c.depth);
 for(const item of whales){
  const c=item.c,budget=whales.length===1?1:clamp(c.buddy?1-primaryShare:primaryShare,.12,.88);
  prepareWhale(c);drawWhaleMist(c,budget,true);drawWhaleParticles(c,budget);drawWhaleGlints(c.buddy?buddyPal:pal,c,budget);emitStarWake(c);
 }
}
app.dataset.whaleRenderer=gl?'webgl-particles':'canvas-particles';

// Celestial Rays — original, seamless spotted eagle-ray-inspired particle skin.
// The entire animal is sampled from one continuous anatomical surface; a
// travelling wave bends the wings at their roots, not at disconnected hinges.
const RAY_SPAN=2.16,RAY_RINGS=44,RAY_TAIL=3.12,RAY_ROOT=-1.23;
// Eagle-ray anatomy: rounded projecting rostrum, muscular disc, swept
// pointed fins with incurved trailing edges, small pelvic lobes.
const rayProfile=[
 [0,1.40,RAY_ROOT,.33],[.045,1.38,-1.225,.328],[.095,1.27,-1.19,.306],
 [.145,1.02,-1.07,.259],[.22,.81,-.87,.18],[.30,.66,-.71,.112],
 [.43,.46,-.57,.070],[.57,.20,-.59,.047],[.72,-.06,-.70,.032],
 [.86,-.34,-.77,.019],[.95,-.57,-.79,.008],[1,-.76,-.76,.001]
];
function rayCurve(s,k){
 s=clamp(s,0,1);let j=0;while(j<rayProfile.length-2&&s>rayProfile[j+1][0])j++;
 const a=rayProfile[j],b=rayProfile[j+1],l=rayProfile[Math.max(0,j-1)],r=rayProfile[Math.min(rayProfile.length-1,j+2)],h=b[0]-a[0],v=(s-a[0])/h;
 const m0=(b[k]-l[k])/(b[0]-l[0]),m1=(r[k]-a[k])/(r[0]-a[0]),v2=v*v,v3=v2*v;
 return (2*v3-3*v2+1)*a[k]+(v3-2*v2+v)*h*m0+(-2*v3+3*v2)*b[k]+(v3-v2)*h*m1;
}
// The whale's palette is spatially blended into nebula clouds instead of
// assigning a flat colour to each animal. The field is attached to the
// anatomical coordinates, so the colour follows its flexing fins.
function rayNebula(s,u,side){
 const v=.50+.28*S(7.3*u+4.8*s+side*.66+.66*S(s*9.1))+.18*S(11.2*s-5.8*u+side*.52)+.09*S(16.1*u+8.9*s);
 return smooth01(clamp(v,0,1));
}
function rayTintRamp(stops){
 return Array.from({length:48},(_,i)=>{
  const t=i/47*(stops.length-1),j=Math.min(stops.length-2,Math.floor(t)),v=t-j;
  return stops[j].map((x,k)=>mix(x,stops[j+1][k],v));
 });
}
const rayNebulaSkin=rayTintRamp([skinColors[0],skinColors[1],skinColors[2],skinColors[5],skinColors[6]]);
const rayNebulaFog=rayTintRamp([fogColors[0],fogColors[1],fogColors[3],fogColors[4],fogColors[5]]);
function raySkinPoint(s,u,side,up,kind=0,depth=1){
 s=clamp(s,0,.9999);u=clamp(u,.001,.999);
 const lead=rayCurve(s,1),trail=rayCurve(s,2),thick=Math.max(.002,rayCurve(s,3));
 const core=Math.exp(-Math.pow(s/.18,2)),nose=Math.exp(-Math.pow((u-.08)/.135,2))*core;
 // Blunt, projecting snout with a slight downward curve and a rounded
 // forehead. The dorsal and ventral surfaces still meet at the edges.
 const medial=-.075*nose+.035*core*S(PI*u);
 const dorsal=up>0?.18*Math.exp(-Math.pow(s/.034,2)-Math.pow((u-.90)/.060,2)):0;
 const y=medial+(up*thick*(1+.14*nose)*Math.pow(S(PI*u),.53)*(up<0?.72:1)+dorsal)*depth;
 const neb=rayNebula(s,u,side);
 const hotspot=clamp(Math.exp(-Math.pow((s-.18)/.105,2)-Math.pow((u-.56)/.13,2))+.66*Math.exp(-Math.pow((s-.68)/.13,2)-Math.pow((u-.36)/.18,2)),0,1);
 return {s,u,side,y,x:mix(lead,trail,u),kind,up,neb,hotspot,phase:rand(0,TAU),j:rand(.65,1.25)};
}
let raySkin=null,rayMist=null,raySchool=[],rayAge=0,rayTrails=[],rayFrameDt=0;
// Rays travel and stroke more briskly than the calm whale; use one
// continuous swim clock so their positions, banks and wing phases agree.
const RAY_SWIM_SPEED=1.65;
// Same icy-blue, lavender, ivory and tiny gold highlights as Celestial Whale.
// Every member belongs to one family of colours, without emerald/green pods.
const rayPalettes=[
 [skinColors[0],skinColors[1],skinColors[2],skinColors[4],skinColors[4],skinColors[5],skinColors[7],skinColors[6],skinColors[8]]
];
function buildRaySkin(){
 if(raySkin)return;
 const points=[],mist=[];
 // Sample according to chord width, not a rectangular grid.
 while(points.length<7200){
  const s=R(),u=R(),side=R()<.5?-1:1,up=R()<.60?1:-1;
  if(R()*2.65>rayCurve(s,1)-rayCurve(s,2))continue;
  points.push(raySkinPoint(s,u,side,up,0,R()<.08?rand(.30,.92):1));
 }
 // Fine luminous stardust along the leading/trailing silhouette and
 // softly broken filigree. Their densities taper near the tips.
 for(let i=0;i<1950;i++){
  const s=Math.pow(R(),.91),side=R()<.5?-1:1,up=R()<.55?1:-1,u=R()<.56?rand(.002,.037):rand(.958,.998);
  points.push(raySkinPoint(s,u,side,up,1));
 }
 for(let i=0;i<1250;i++){
  const s=rand(.12,.94),side=R()<.5?-1:1,u=clamp([.22,.43,.65,.82][i%4]+.065*S(s*7+i%4)+rand(-.021,.021),.07,.94);
  points.push(raySkinPoint(s,u,side,1,i%23===0?4:3));
 }
 // Pearl-white star clusters on the dorsal wing. Irregular spotted pattern
 // belongs to the continuous skin and follows the full deformation.
 for(const side of [-1,1])for(let row=0;row<12;row++){
  const s0=.06+row*.076+rand(-.022,.022),chord=rayCurve(s0,1)-rayCurve(s0,2);
  const per=Math.max(2,Math.round(chord*5));
  for(let j=0;j<per;j++){
   const u0=(j+.62+rand(-.16,.16))/(per+.18),r=rand(.015,.037)*(1-.28*s0);
   if(u0<.055||u0>.94)continue;
   for(let k=0;k<15;k++){
    const a=rand(0,TAU),rr=r*Math.sqrt(R()),ds=C(a)*rr/RAY_SPAN,du=S(a)*rr/Math.max(.10,chord);
    const p=raySkinPoint(s0+ds,u0+du,side,1,2);
    p.j*=k===0?1.45:.92;points.push(p);
   }
  }
 }
 // A single slender tapering whip, flexing from the same central body.
 for(let i=0;i<1250;i++){
  const u=Math.pow(R(),.84),a=rand(0,TAU),r=.051*Math.pow(1-u,1.9)+.0025;
  points.push({kind:5,u,s:0,side:1,x:RAY_ROOT-RAY_TAIL*u,y:r*C(a),z:r*S(a),phase:rand(0,TAU),j:rand(.55,1.02)});
 }
 while(mist.length<1700){
  const s=R(),u=R(),side=R()<.5?-1:1,up=R()<.55?1:-1;
  if(R()*2.65>rayCurve(s,1)-rayCurve(s,2))continue;
  mist.push(raySkinPoint(s,u,side,up,0,rand(.10,.90)));
 }
 // A thicker head/shoulder, rostrum, fin roots and small dorsal ridge.
 // Sample these directly on the same deformed surface, not separate pieces.
 for(let i=0;i<1050;i++){
  const s=Math.pow(R(),1.7)*.24,u=i%4===0?rand(.006,.13):rand(.07,.86),side=R()<.5?-1:1;
  points.push(raySkinPoint(s,u,side,R()<.66?1:-1,i%4===0?1:0));
 }
 for(let i=0;i<240;i++)points.push(raySkinPoint(rand(0,.051),rand(.83,.965),R()<.5?-1:1,1,0));
 // On the underside, five understated curved gill rows near each shoulder.
 for(const side of [-1,1])for(let row=0;row<5;row++)for(let k=0;k<45;k++){
  const v=k/44,s=.065+.105*v,u=.34+row*.044+.028*S(PI*v);
  points.push(raySkinPoint(s,u+rand(-.006,.006),side,-1,3));
 }
 // Tiny stellar nuclei in a few blue-violet clouds, scattered across
 // the continuous surface rather than floating as separate ornaments.
 for(let i=0;i<420;i++){
  const k=i%3,s=clamp([.17,.42,.69][k]+normal()*.049,0,.97),u=clamp([.56,.73,.35][k]+normal()*.064,.025,.97);
  points.push(raySkinPoint(s,u,R()<.5?-1:1,R()<.78?1:-1,6));
 }
 raySkin=shuffled(points);rayMist=shuffled(mist);
}
// One cohesive school, moving through a single shared migration path.
// Staggered 3D spacing keeps neighbors together without a rigid grid.
let rayFlock=null;
function flockCenter(time){
 const g=rayFlock,theta=g.phase+.027*time+.11*S(time*.012+g.seed);
 const x=9.4*S(theta)+.44*S(time*.010+.7);
 const y=1.55*S(theta+.45)+.45*S(theta*2+g.seed)+.42*S(time*.018);
 const z=-24.3+9.1*C(theta)+.35*S(time*.015+.4);
 return [x,y,z];
}
function flockFrame(time){
 const p=flockCenter(time),a=flockCenter(time-.15),b=flockCenter(time+.15);
 const f=unit3(b.map((v,i)=>v-a[i])),side=unit3(cross3(f,[0,1,0])),up=unit3(cross3(side,f));
 return {p,f,side,up};
}
function resetRaySchool(){
 buildRaySkin();raySchool=[];rayTrails=[];rayAge=0;rayFrameDt=0;
 rayFlock={phase:-.22,seed:rand(0,TAU)};
 const slots=[];
 // Irregular ellipsoidal packing; separation in all three dimensions.
 // 27 positions, all stored relative to the same moving coordinate frame.
 const rows=[3,5,6,6,5,2],longs=[6.1,3.68,1.22,-1.22,-3.68,-6.1];
 for(let row=0;row<rows.length;row++)for(let j=0;j<rows[row];j++){
  const count=rows[row],lane=j-(count-1)*.5;
  slots.push({long:longs[row]+rand(-.44,.44),lateral:lane*1.92+(row%2?.36:-.36)+rand(-.41,.41),height:1.66*S(j*2.15+row*1.67)+rand(-.63,.63)});
 }
 for(const [i,p] of slots.entries()){
  const scale=rand(.61,.84);
  raySchool.push({g:rayFlock,tier:1,id:i,scale,long:p.long,lateral:p.lateral,height:p.height,seed:rand(0,TAU),wingPhase:rand(0,TAU),wingRate:rand(.58,.79),wingAmp:rand(.88,1.12),bankBase:rand(.28,.55),palette:0,q:null,bank:0,world:[0,0,0],matrix:null,wing:new Float32Array(2*(RAY_RINGS+1)*3),trailClock:rand(0,.6),renderWeight:0});
 }
 app.dataset.rayCount=String(raySchool.length);app.dataset.rayFlocks='1';
 updateRaySchool(0,true);
}
function rayTrack(r,time){
 const frame=flockFrame(time),{p,f,side,up}=frame;
 // Slow contraction/expansion of the same school, plus local swimming
 // variation. No separate orbits and no detached foreground animals.
 const breathe=1+.10*S(time*.041+rayFlock.seed);
 const forward=r.long*(1+.045*S(time*.034))+ .18*S(time*.079+r.seed);
 const lateral=r.lateral*breathe+.22*S(time*.064+r.seed);
 const height=r.height+.23*S(time*.081+r.seed)+.18*S(time*.045+r.long*.31);
 return p.map((v,i)=>v+f[i]*forward+side[i]*lateral+up[i]*height);
}
function rayPose(r,dt,initial=false){
 const p=rayTrack(r,rayAge),before=rayTrack(r,rayAge-.10),after=rayTrack(r,rayAge+.10),f=unit3(after.map((x,i)=>x-before[i]));
 let q=r.q;
 if(initial||!q){
  q=qSwing([1,0,0],f);
  const m=quatMatrix(q),u=[m[1],m[4],m[7]],ideal=unit3(add3([0,1,0],f,-f[1]));
  if(Math.hypot(f[0],f[2])>.16)q=qNorm(quatMul(q,qX(Math.atan2(dot3(cross3(u,ideal),f),dot3(u,ideal)))));
 }else{
  let m=quatMatrix(q),old=[m[0],m[3],m[6]];
  q=qNorm(quatMul(qLimited(qSwing(old,f),.57*dt),q));
  m=quatMatrix(q);old=[m[0],m[3],m[6]];const u=[m[1],m[4],m[7]],h=Math.hypot(old[0],old[2]);
  if(h>.20){const ideal=unit3(add3([0,1,0],old,-old[1])),a=Math.atan2(dot3(cross3(u,ideal),old),dot3(u,ideal));q=qNorm(quatMul(q,qX(clamp(a*.35,-.12,.12)*smooth01((h-.20)/.45)*dt)))}
 }
 const v0=unit3(p.map((x,i)=>x-before[i])),v1=unit3(after.map((x,i)=>x-p[i])),bend=v1.map((x,i)=>(x-v0[i])/.10),m=quatMatrix(q);
 const curve=dot3(bend,[m[2],m[5],m[8]]);
 const desired=clamp(r.bankBase+.38*S(rayAge*.027+.70)+.12*S(rayAge*.052+r.seed)-curve*1.25,-1.14,1.14);
 r.bank=initial?desired:mix(r.bank,desired,1-Math.exp(-dt*.93));
 r.q=q;r.matrix=quatMatrix(quatMul(q,qX(r.bank)));r.world=p;r.depth=-p[2];r.forward=f;
 r.focal=focalLength();r.phase=r.wingPhase+rayAge*r.wingRate+.12*S(rayAge*.13+r.seed);
 r.glide=.72+.28*(.5+.5*S(rayAge*.079+r.seed));
}
function updateRaySchool(dt,initial=false){
 if(!auto&&!initial)dt=0;rayFrameDt=dt;const swimDt=dt*RAY_SWIM_SPEED;rayAge+=swimDt;
 for(let i=rayTrails.length-1;i>=0;i--){const p=rayTrails[i];p.life-=dt;if(p.life<=0)rayTrails.splice(i,1)}
 for(const r of raySchool){rayPose(r,swimDt,initial);r.trailClock+=dt}
}
function prepareRayWing(r){
 // Integrate curved cross-sections at equal arc-length intervals. The
 // underside and the dorsal spots follow exactly the same flexible skin.
 const step=RAY_SPAN/RAY_RINGS,arr=r.wing;
 for(let side=0;side<2;side++){
  let z=0,y=0,old=0,base=side*(RAY_RINGS+1)*3,lag=side===0?-.11:.11;
  arr[base]=arr[base+1]=arr[base+2]=0;
  for(let i=1;i<=RAY_RINGS;i++){
   const s=i/RAY_RINGS,env=Math.pow(smooth01((s-.08)/.92),.85),angle=(1.22*r.wingAmp*r.glide*S(r.phase-s*1.88+lag)+.15*S(r.phase*1.9-s*2.7))*env+.09*s;
   const mid=(old+angle)*.5;z+=step*C(mid);y+=step*S(mid);let k=base+i*3;
   arr[k]=z;arr[k+1]=y;arr[k+2]=angle;old=angle;
  }
 }
}
const rayQ=new Float32Array(6),rayWorld=new Float32Array(3);
function rayProject(r,p){
 let x=p.x,y=p.y,z=0,front=1;
 if(p.kind===5){
  const u=p.u,env=Math.pow(u,1.4);y+=.19*env*S(r.phase-u*3.5)+.045*u;z=p.z+.24*env*S(r.phase*.67-u*3.9+r.bank);
 }else{
  const j=p.s*RAY_RINGS,i=Math.min(RAY_RINGS-1,Math.floor(j)),f=j-i,k=(p.side<0?0:(RAY_RINGS+1)*3)+i*3,w=r.wing;
  let span=mix(w[k],w[k+3],f),lift=mix(w[k+1],w[k+4],f),a=mix(w[k+2],w[k+5],f);
  // Chord-wise twist: the trailing edge ripples slightly after the leading
  // edge. This keeps the moving outline soft instead of folding like paper.
  const twist=(p.u-.5)*.27*p.s*p.s*S(r.phase-p.s*1.75-.65);
  const thickness=y;y=lift+thickness*C(a)+twist;z=p.side*(span-thickness*S(a));
  const m=r.matrix;
  front=(p.up||1)*(m[7]*C(a)-p.side*m[8]*S(a));
  x+=.055*p.s*p.s*S(r.phase-p.s*1.65+p.u*.7);
 }
 // Tiny body heave and a flexible rear-body wave; the nose stays stable.
 y+=.035*S(r.phase-.25)+.05*Math.max(0,-x-.25)*S(r.phase-1.20+x*.6);
 const m=r.matrix,scale=r.scale,wx=r.world[0]+scale*(m[0]*x+m[1]*y+m[2]*z),wy=r.world[1]+scale*(m[3]*x+m[4]*y+m[5]*z),wz=r.world[2]+scale*(m[6]*x+m[7]*y+m[8]*z),d=-wz,F=r.focal;
 rayWorld[0]=wx;rayWorld[1]=wy;rayWorld[2]=wz;
 if(d<=NEAR_PLANE){rayQ[0]=rayQ[1]=-1e8;rayQ[2]=0;rayQ[3]=0;rayQ[4]=d;return rayQ}
 rayQ[0]=W*.5+wx*F/d;rayQ[1]=H*.5-wy*F/d;rayQ[2]=F/d*scale;rayQ[3]=smooth01((d-NEAR_PLANE)/.85);rayQ[4]=d;rayQ[5]=front;return rayQ;
}
const rayProbes=[];
for(const side of [-1,1])for(let i=0;i<=10;i++)for(const u of [.002,.42,.998])
 rayProbes.push(raySkinPoint(i/10,u,side,1));
for(const u of [.0,.5,.99])rayProbes.push({kind:5,x:RAY_ROOT-RAY_TAIL*u,y:0,z:0,u,s:0,side:1});
function rayBounds(r){
 const F=focalLength(),d=r.depth,px=W*.5+r.world[0]*F/d,py=H*.5-r.world[1]*F/d,ps=F/d*r.scale;
 const margin=4.4*r.scale*F/Math.max(.8,d-3.0*r.scale);
 if(px+margin<-45||px-margin>W+45||py+margin<-45||py-margin>H+45)return null;
 prepareRayWing(r);
 let l=Infinity,top=Infinity,right=-Infinity,bottom=-Infinity;
 for(const p of rayProbes){
  const q=rayProject(r,p);if(q[3]<=.001)continue;
  l=Math.min(l,q[0]);right=Math.max(right,q[0]);top=Math.min(top,q[1]);bottom=Math.max(bottom,q[1]);
 }
 if(right<-55||l>W+55||bottom<-55||top>H+55)return null;
 // Estimate body coverage separately from its long, almost weightless tail.
 const area=Math.max(0,Math.min(W,px+ps*1.85)-Math.max(0,px-ps*1.85))*Math.max(0,Math.min(H,py+ps*1.45)-Math.max(0,py-ps*1.45))/(W*H);
 const weight=Math.pow(Math.max(.0007,area),.58)*(r.tier===0?1.27:r.tier===1?1:.78);
 return {r,ps,weight,area};
}
function emitRayTrail(r){
 if(r.id%3!==0||!auto||r.trailClock<.52)return;r.trailClock%=.52;
 const q=rayProject(r,{kind:5,x:RAY_ROOT-RAY_TAIL*.85,y:0,z:0,u:.85,s:0,side:1});
 if(q[3]<.05||q[0]<-55||q[0]>W+55||q[1]<-55||q[1]>H+55)return;
 for(let i=0;i<2;i++){const life=rand(3.8,6.2);rayTrails.push({x:rayWorld[0]+normal()*.07,y:rayWorld[1]+normal()*.08,z:rayWorld[2]+normal()*.07,life,max:life,size:rand(1.3,3.2),palette:r.palette})}
 if(rayTrails.length>220)rayTrails.splice(0,rayTrails.length-220);
}
function drawRayTrails(){
 const F=focalLength();
 for(const p of rayTrails){const d=-p.z;if(d<=NEAR_PLANE)continue;const f=p.life/p.max;add(W*.5+p.x*F/d,H*.5-p.y*F/d,p.size*clamp(Math.sqrt(F/d/100),.5,1.6),rayPalettes[p.palette][2],.48*f*f)}
}
function drawRayAnimal(info,n){
 const r=info.r,colors=rayPalettes[r.palette];
 const unit=clamp(Math.sqrt(info.ps/110),.92,1.90),opacity=clamp(1.10-r.depth*.011,.72,.97);
 const light=Math.sqrt(radiance),clock=t*1.12+r.seed;
 // Translucent nebulae inside the body: the very same blue/violet fog
 // ramp used for Celestial Whale, with a little pale blue stellar light.
 const fogN=Math.min(rayMist.length,Math.max(54,Math.round(n*.22)));
 for(let i=0;i<fogN;i++){
  const p=rayMist[i],q=rayProject(r,p);if(q[3]<=.01)continue;
  const hue=clamp(p.neb+.075*S(r.seed+p.s*3.1),0,1);
  const col=rayNebulaFog[Math.round(hue*47)];
  const fog=clamp(q[2]*(.25+.18*(.5+.5*S(p.phase))),7,88);
  add(q[0],q[1],fog,col,(.064+.031*S(p.phase+clock)**2)*(.79+.51*(1-p.s)+.42*p.hotspot)*opacity*q[3]*light,true);
  if(p.hotspot>.58&&i%4===0)add(q[0],q[1],fog*.62,skinColors[hue>.58?6:1],.122*p.hotspot*opacity*q[3],true);
 }
 for(let i=0;i<n;i++){
  const p=raySkin[i],q=rayProject(r,p);if(q[3]<.006||q[0]<-55||q[0]>W+55||q[1]<-55||q[1]>H+55)continue;
  const tw=.5+.5*S(clock*(.91+(i%7)*.038)+p.phase),spark=tw*tw*tw;
  const perspective=clamp(q[2]/Math.max(.001,info.ps),.48,2.25),neb=p.neb??.30,hue=clamp(neb+.065*S(r.seed+p.s*3.1),0,1);
  const tint=rayNebulaSkin[Math.round(hue*47)];
  let color=tint,alpha=(.40+.47*spark)*(.85+.29*(1-p.s)),size=2.12+.93*spark;
  // Like the whale's fine gold/white filigree, the leading edge shines
  // with pinprick stars rather than a hard luminous stroke.
  if(p.kind===1){
   color=i%5===0?colors[6]:i%3===0?colors[4]:hue>.62?colors[7]:colors[2];
   alpha=.76+.40*spark;size=2.37+1.04*spark;
  }else if(p.kind===2){
   color=i%13===0?colors[6]:colors[4];alpha=.72+.44*spark;size=2.45+1.55*spark;
  }else if(p.kind===3){
   color=i%5===0?colors[6]:i%4===0?colors[4]:hue>.50?colors[7]:colors[2];alpha=.43+.53*spark;size=1.96+1.04*spark;
  }else if(p.kind===4){color=colors[6];alpha=.72+.42*spark;size=2.10+1.5*spark}
  else if(p.kind===5){color=i%11===0?colors[7]:i%17===0?colors[6]:colors[2];alpha=(.78+.37*spark)*(1-.49*p.u);size=(2.05+.84*spark)*(1-.31*p.u)}
  else if(p.kind===6){
   color=i%7===0?colors[4]:hue>.57?colors[7]:colors[2];alpha=.63+.41*spark;size=2.55+1.7*spark;
  }else if(i%7===0){color=hue>.64?colors[7]:colors[2];alpha+=.20}
  if(p.kind!==5){
   const f=q[5],rim=Math.pow(1-Math.min(1,Math.abs(f)),1.7);
   alpha*=f>=0?1.06:.66+.25*rim;
   if(p.kind===0)alpha+=.18*rim;
  }
  const jewel=(p.kind===2||p.kind===4||p.kind===6)&&i%53===0&&spark>.35;
  add(q[0],q[1],size*p.j*unit*perspective*light,color,alpha*light*opacity*q[3],false,true);
  if(jewel)add(q[0],q[1],(7+7*spark)*unit*perspective,colors[4],.48*spark*opacity*q[3]);
  if(p.kind===1&&i%7===0)add(q[0],q[1],(5.5+4*spark)*unit*perspective,hue>.62?colors[7]:colors[2],.13*opacity*q[3],true);
 }
 // Fine thread of stars running along the tapering whip; fixed small
 // budget so even distant members remain recognizably eagle rays.
 const tailN=Math.round(clamp(info.ps*.72,38,96));
 for(let j=0;j<tailN;j++){
  const u=(j+.4)/tailN,q=rayProject(r,{kind:5,x:RAY_ROOT-RAY_TAIL*u,y:0,z:0,u,s:0,side:1});
  if(q[3]<.01)continue;
  const glint=.56+.44*S(t*1.2+u*17+r.seed);
  add(q[0],q[1],(1.72+.58*glint)*unit*(1-.40*u),colors[j%13===0?6:j%9===0?4:1],(.60+.28*glint)*(1-.48*u)*opacity*q[3],false,true);
 }
 // Subtle eye stars flank the pointed rostrum; never cartoon eyes.
 if(r.tier!==2&&info.ps>43)for(const side of [-1,1]){
  const p=raySkinPoint(.126,.15,side,1,2);p.y+=.022;const q=rayProject(r,p);
  add(q[0],q[1],Math.max(3,unit*4.7),colors[0],.34*opacity*q[3],true);add(q[0],q[1],Math.max(2,unit*2.7),colors[4],.85*opacity*q[3]);
 }
 emitRayTrail(r);
}
function drawRaySchool(){
 if(!raySchool.length)return;drawRayTrails();
 const visible=raySchool.map(rayBounds).filter(Boolean);
 const cap=(gl?{lite:12500,balanced:24500,high:27500}:{lite:6800,balanced:14000,high:18300})[quality]*(W<H?.82:1);
 const sum=visible.reduce((a,b)=>a+b.weight,0)||1;
 app.dataset.rayVisible=String(visible.filter(v=>v.area>.001).length);
 for(const info of visible.sort((a,b)=>b.r.depth-a.r.depth)){
  const n=Math.min(raySkin.length,Math.max(75,Math.floor(cap*(.88*info.weight/sum+.12/Math.max(1,visible.length)))));
  drawRayAnimal(info,n);
 }
}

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
function resize(){const w=app.clientWidth||innerWidth,h=app.clientHeight||innerHeight;if(w!==W||h!==H)starWake=[];W=w;H=h;dpr=Math.min(devicePixelRatio||1,quality==='lite'?1:quality==='high'?1.7:1.25);renderCanvas.width=Math.round(W*dpr);renderCanvas.height=Math.round(H*dpr);if(ctx)ctx.setTransform(dpr,0,0,dpr,0,0);trace.width=Math.round(W*dpr);trace.height=Math.round(H*dpr);pen.setTransform(dpr,0,0,dpr,0,0)}
function message(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,1900)}
function setAccent(color){accent=hex(color);accentMix=1}
function burst(x=W/2,y=H*.41,col=palettes[mode][0],power=1){const rgb=hex(col);for(let j=0;j<(gl?260:140)*power;j++){let a=R()*TAU,v=rand(24,280)*power;sparks.push({x,y,vx:C(a)*v,vy:S(a)*v,r:rand(2,7),life:rand(.5,1.8),max:1.8,c:rgb})}if(sparks.length>1250)sparks.splice(0,sparks.length-1250);energy=1}
function cast(i,x,y){let s=spells[i];setAccent(s[2]);burst(x,y,s[2]);message(s[0]);chime(270+i*110)}
function whaleSpark(x=W/2,y=H*(immersion?.50:.41)){burst(x,y,'#a4f5ee',.75);chime(360)}
function feed(){burst(W/2,H*(immersion?.5:.41),'#eeb66a',.65);energy=1.5;message('Energy absorbed');chime(210)}
function chooseElement(i){element=i;setAccent(elements[i][1]);burst(W/2,H*(immersion?.5:.41),elements[i][1],1.1);renderContext();message(elements[i][0]);chime(440+i*75)}
function awaken(){setAccent(aura[orbHue]);burst(W/2,H*(immersion?.5:.41),aura[orbHue],1.1);message('Aether awakened');chime(490)}
function openPortal(i){realm=i===undefined?(opened?(realm+1)%4:0):i;opened=true;setAccent(realms[realm][1]);burst(W/2,H*(immersion?.5:.41),realms[realm][1]);message(realms[realm][0]);renderContext();chime(340)}
function switchMode(n,quiet=false){whaleView='interactive';cine=null;closeBuddy=null;seaSpray=[];starWake=[];seaRipples=[];app.classList.remove('free-swim');app.dataset.whaleView='interactive';delete app.dataset.whalePass;delete app.dataset.whaleRoute;mode=expanded.includes(n)?n:0;zoomTo=1;rxTo=mode===5?.58:0;ryTo=mode===5?-.27:0;spin=0;app.classList.toggle('whale-realm',mode===5);app.classList.toggle('rays-realm',mode===8);if(mode===8){auto=true;resetRaySchool()}else{raySchool=[];rayTrails=[];delete app.dataset.rayCount;delete app.dataset.rayVisible}energy=.45;accent=null;accentMix=0;if(mode===7)setAccent(elements[element][1]);opened=false;page=0;turn=0;linked=[];retarget();makeNodes();$('heading').textContent=modes[mode].name;$('instruction').textContent=modes[mode].instruction;app.style.setProperty('--aura',wash[mode]);document.querySelectorAll('[data-mode]').forEach(b=>{let yes=+b.dataset.mode===mode;b.classList.toggle('selected',yes);b.setAttribute('aria-pressed',String(yes))});renderContext();if(!quiet){message(modes[mode].name);chime(260+mode*70)}}
function contextButton(label,fn,selected=false,toggle=false){for(let id of ['context','menuContext']){let b=document.createElement('button');b.textContent=label;b.onclick=()=>{fn();if(id==='menuContext')menu(false)};if(selected)b.classList.add('selected');if(toggle)b.setAttribute('aria-pressed',String(selected));$(id).appendChild(b)}}
function renderContext(){ $('rotate').textContent=(mode===8||mode===5&&whaleView!=='interactive')?(auto?'Pause swim':'Resume swim'):(auto?'Pause ambient rotation':'Resume ambient rotation');$('context').replaceChildren();$('menuContext').replaceChildren();if(mode===0)spells.forEach((s,i)=>contextButton(s[1],()=>cast(i)));if(mode===5){contextButton('Interactive',()=>setWhaleView('interactive'),whaleView==='interactive',true);contextButton('Free Swim',()=>setWhaleView('free'),whaleView==='free',true);contextButton('Whale Duet',()=>setWhaleView('close'),whaleView==='close',true);if(whaleView==='interactive')contextButton('Release stardust',()=>whaleSpark());else{let b=document.createElement('button');b.textContent=auto?'Pause swim':'Resume swim';b.onclick=()=>{auto=!auto;renderContext()};$('context').appendChild(b)}}if(mode===8)contextButton(auto?'Pause swim':'Resume swim',()=>{auto=!auto;renderContext()});if(mode===6)contextButton('Feed energy',feed);if(mode===7)elements.forEach((e,i)=>contextButton(e[0],()=>chooseElement(i),i===element));if(mode===2){contextButton('Awaken',awaken);contextButton('Change aura',()=>{orbHue=(orbHue+1)%4;awaken()})}if(mode===3){realms.forEach((r,i)=>contextButton(r[0],()=>openPortal(i),opened&&realm===i));if(opened)contextButton('Close portal',()=>{opened=false;accentMix=0;renderContext()})}if(mode===4){contextButton('Clear constellation',()=>{linked=[];message('Constellation cleared')});contextButton(auto?'Pause orbit':'Resume orbit',()=>{auto=!auto;renderContext()})}}
function colorFor(d){return PAL[mode][d.c]}
function animate(now){requestAnimationFrame(animate);let dt=Math.min((now-prev)/1000||.016,.1);prev=now;t+=dt;if(auto)orbitTime+=dt;energy*=Math.exp(-dt*1.55);turn=Math.max(0,turn-dt*1.2);accentMix=Math.max(mode===3&&opened?.8:mode===7&&accent?1:mode===2&&accent?.44:0,accentMix-dt*.22);morph=Math.min(1,morph+dt*.62);zoom=mix(zoom,zoomTo,.09);rx=mix(rx,rxTo,.075);ry=mix(ry,ryTo,.075);if(auto&&pointers.size===0)spin+=dt*(mode===4?.085:.029);if(mode===5&&whaleView==='free')updateCinema(dt);else if(mode===5&&whaleView==='close')updateCloseCinema(dt);else if(mode===8)updateRaySchool(dt);begin();if(mode===5&&whaleView!=='interactive'){drawStarSea();drawStarWake();}if(mode===5&&whaleView!=='close'&&(whaleView==='interactive'||cine?.visible))drawWhaleMist();
 const pal=mode===7?[hex(elements[element][1]),hex(elements[element][1]),[.94,.98,1],hex(elements[element][1])]:PAL[mode], strength=energy*.7, cx=W*.5,cy=H*(immersion?.5:.41);const sparkPal=pal.map(col=>accent&&accentMix>0?[mix(col[0],accent[0],accentMix*.72),mix(col[1],accent[1],accentMix*.72),mix(col[2],accent[2],accentMix*.72)]:col);
 const starCam=mode===5&&whaleView==='close'?cine?.camera:null;
 for(let s of stars){const parallax=.006+.015*clamp((s.s-1.5)/12,0,1),dx=starCam?starCam[0]*parallax:0,dy=starCam?starCam[1]*parallax*W/H:0;
  let x=(((s.x+S(t*.035+s.p)*.013-(mode===5?orbitTime*(whaleView!=='interactive'?.0014:.006):0)-dx)%1+1)%1)*W,y=(((s.y+C(t*.023+s.p)*.014+dy)%1+1)%1)*H;if(mode===6&&Math.hypot(x-cx,y-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(x,y,s.s*radiance,pal[s.c],s.a*(.85+.4*S(t*s.s*.26+s.p)))}
 for(let p of floor){if(mode===5||mode===8)continue;let q=project(p.x,p.y,p.z);if(mode===6&&Math.hypot(q[0]-cx,q[1]-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(q[0],q[1],p.s*q[2]*radiance,pal[p.c],p.a*(.85+.35*S(t+p.phase)))}
 const drift=mode===3?.065:mode===2?.075:.034, angle=orbitTime*(mode===3?.33:mode===4?.09:mode===0?.035:0);
 const ca=C(angle),sa=S(angle), touch=pointer&&pointers.size>0?pointer:null;
 if(mode!==5&&mode!==8)for(let di=0;di<dots.length;di++){let d=dots[di];let spring=1-Math.exp(-dt*(4.5+4*morph));d.x=mix(d.x,d.tx,spring);d.y=mix(d.y,d.ty,spring);d.z=mix(d.z,d.tz,spring);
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
 if(mode===8)drawRaySchool();else if(mode===5&&whaleView==='close')drawWhaleDuet(pal);else if(mode===5&&(whaleView==='interactive'||cine?.visible)){drawWhaleParticles();drawWhaleGlints(pal);if(whaleView!=='interactive')emitStarWake();}
 if(mode===4){for(const n of nodes){let q=project(n.x,n.y,n.z);n.p=q;let selected=linked.includes(n);add(q[0],q[1],selected?20:13,selected?pal[2]:pal[0],.95);add(q[0],q[1],selected?35:24,pal[2],.25)}}
 for(let j=sparks.length-1;j>=0;j--){let s=sparks[j];s.life-=dt;if(s.life<=0){sparks.splice(j,1);continue}s.x+=s.vx*dt;s.y+=s.vy*dt;s.vx*=.99;s.vy*=.99;s.vy-=dt*7;add(s.x,s.y,s.r,s.c,Math.min(1,s.life/s.max)*.86)}
 finish();pen.clearRect(0,0,W,H);if(mode===4&&linked.length>1){pen.beginPath();linked.forEach((n,i)=>i?pen.lineTo(n.p[0],n.p[1]):pen.moveTo(n.p[0],n.p[1]));pen.strokeStyle='#deb8729c';pen.lineWidth=1;pen.shadowColor='#ffc46c';pen.shadowBlur=8;pen.stroke();pen.shadowBlur=0}

}
let moved=false,pinched=false;
trace.addEventListener('pointerdown',e=>{if(mode===8||mode===5&&whaleView!=='interactive')return;trace.setPointerCapture(e.pointerId);pointer={x:e.clientX,y:e.clientY};pointers.set(e.pointerId,pointer);if(pointers.size===1){startPoint=pointer;moved=false;pinched=false}else if(pointers.size===2){let a=[...pointers.values()];pinch=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);pinched=true}});
trace.addEventListener('pointermove',e=>{if(!pointers.has(e.pointerId))return;let old=pointers.get(e.pointerId),p={x:e.clientX,y:e.clientY};pointer=p;pointers.set(e.pointerId,p);if(pointers.size===2){let a=[...pointers.values()],d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);if(pinch>0)zoomTo=clamp(zoomTo*d/pinch,.6,2.1);pinch=d;return}if(pinched)return;let dx=p.x-old.x,dy=p.y-old.y;if(startPoint&&Math.hypot(p.x-startPoint.x,p.y-startPoint.y)>14)moved=true;ryTo+=dx*.007;rxTo=clamp(rxTo+dy*.006,-1.2,1.2)});
function end(e){if(!pointers.has(e.pointerId))return;pointers.delete(e.pointerId);if(pointers.size)return;pointer=null;if(!pinched&&e.type!=='pointercancel'){if(!moved){if(mode===0)cast(3,e.clientX,e.clientY);if(mode===5)whaleSpark(e.clientX,e.clientY);if(mode===6)feed();if(mode===7)chooseElement(element);if(mode===2)awaken();if(mode===3)openPortal();if(mode===4){let best=null,min=75;for(let n of nodes){if(!n.p||typeof n.p==='number')continue;let d=Math.hypot(n.p[0]-e.clientX,n.p[1]-e.clientY);if(d<min){min=d;best=n}}if(best&&!linked.includes(best)){linked.push(best);burst(best.p[0],best.p[1],palettes[4][2],.35);message(linked.length+' stars linked')}else burst(e.clientX,e.clientY,palettes[4][0],.3)}}}startPoint=null;pinched=false}
trace.addEventListener('pointerup',end);trace.addEventListener('pointercancel',end);trace.addEventListener('wheel',e=>{e.preventDefault();if(mode===8||mode===5&&whaleView!=='interactive')return;zoomTo=clamp(zoomTo*Math.exp(-e.deltaY*.001),.6,2.1)},{passive:false});
function chime(f){if(muted)return;try{audioCtx??=new (window.AudioContext||window.webkitAudioContext)();if(audioCtx.state==='suspended')audioCtx.resume();let at=audioCtx.currentTime,n=audioCtx.createBuffer(1,Math.floor(audioCtx.sampleRate*.42),audioCtx.sampleRate),b=n.getChannelData(0);for(let j=0;j<b.length;j++){let t=j/b.length;b[j]=(R()*2-1)*Math.sin(t*PI)*Math.pow(1-t,2)}let src=audioCtx.createBufferSource(),filter=audioCtx.createBiquadFilter(),gain=audioCtx.createGain();src.buffer=n;filter.type='bandpass';filter.frequency.setValueAtTime(f*2,at);filter.frequency.exponentialRampToValueAtTime(f*4,at+.4);gain.gain.value=.22;src.connect(filter);filter.connect(gain);gain.connect(audioCtx.destination);src.start()}catch(_){}}
function toggleSound(){muted=!muted;$('sound').classList.toggle('active',!muted);$('sound').setAttribute('aria-label',muted?'Enable sound':'Mute sound');$('soundGlyph').textContent=muted?'♫':'♪';$('soundMenu').textContent=muted?'Enable sound':'Mute sound';if(!muted)chime(440);message(muted?'Sound off':'Sound on')}
function menu(show){$('menuPanel').hidden=!show;$('menu').setAttribute('aria-expanded',String(show))}
function nativeFS(){return document.fullscreenElement||document.webkitFullscreenElement}
function setImmersion(yes){immersion=yes;app.classList.toggle('immersive',yes);$('fullscreen').setAttribute('aria-label',yes?'Exit fullscreen':'Enter fullscreen');$('fullMenu').textContent=yes?'Exit fullscreen':'Enter fullscreen';menu(false);resize()}
function fullscreen(){if(immersion){let f=document.exitFullscreen||document.webkitExitFullscreen;if(nativeFS()&&f)try{Promise.resolve(f.call(document)).catch(()=>{})}catch(_){}setImmersion(false);return}setImmersion(true);let f=app.requestFullscreen||app.webkitRequestFullscreen;if(f)try{Promise.resolve(f.call(app)).catch(()=>message('Immersive view · native fullscreen unavailable'))}catch(_){message('Immersive view · native fullscreen unavailable')}}
function buildNavigation(){for(let id of ['modebar','menuModes'])$(id).replaceChildren();expanded.forEach(i=>{let m=modes[i];for(let [id,full] of [['modebar',false],['menuModes',true]]){let b=document.createElement('button');b.dataset.mode=i;b.setAttribute('aria-pressed','false');let s=document.createElement('span');s.className='glyph';s.textContent=m.glyph;b.append(s,document.createTextNode(full?' '+m.name:m.short));b.onclick=()=>{switchMode(i);menu(false)};$(id).appendChild(b)}});}
buildNavigation();
$('menu').onclick=()=>menu($('menuPanel').hidden);$('closeMenu').onclick=()=>menu(false);$('home').onclick=e=>{e.preventDefault();switchMode(0)};$('sound').onclick=toggleSound;$('soundMenu').onclick=toggleSound;$('fullscreen').onclick=fullscreen;$('fullMenu').onclick=fullscreen;$('reset').onclick=()=>{if(mode===5&&whaleView!=='interactive'){if(whaleView==='close')beginCloseCinema(cine);else beginCinema();auto=true;renderContext()}else switchMode(mode,true);message('Realm restored');menu(false)};
document.querySelectorAll('[data-quality]').forEach(b=>b.onclick=()=>{quality=b.dataset.quality;document.querySelectorAll('[data-quality]').forEach(q=>q.classList.toggle('selected',q===b));populate();resize();message(quality+' quality')});
$('radiance').addEventListener('input',e=>{radiance=Number(e.target.value)/100;$('radianceValue').textContent=e.target.value+'%';app.style.setProperty('--radiance',radiance)});
$('rotate').onclick=()=>{auto=!auto;$('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';renderContext()};
['fullscreenchange','webkitfullscreenchange'].forEach(event=>document.addEventListener(event,()=>{if(!nativeFS()&&immersion)setImmersion(false)}));window.addEventListener('resize',resize);window.addEventListener('blur',()=>{pointers.clear();pointer=null;startPoint=null});window.addEventListener('keydown',e=>{if(e.key==='Escape'){if(!$('menuPanel').hidden)menu(false);else if(immersion)fullscreen()}if(/^[1-8]$/.test(e.key)){let m=expanded[+e.key-1];if(m!==undefined)switchMode(m)}});
canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();fallback();app.dataset.whaleRenderer='canvas-particles';populate();makeBackground();resize()});
populate();makeBackground();switchMode(5,true);for(const d of dots){d.x=d.tx;d.y=d.ty;d.z=d.tz;}morph=1;resize();rx=rxTo;ry=ryTo;setWhaleView('close');requestAnimationFrame(animate);
})();

