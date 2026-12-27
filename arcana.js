(() => {
'use strict';
const $=id=>document.getElementById(id), app=$('app'), world=$('world'), trace=$('trace'), pen=trace.getContext('2d');
const PI=Math.PI,TAU=PI*2,S=Math.sin,C=Math.cos,R=Math.random,clamp=(x,a,b)=>Math.max(a,Math.min(b,x)),mix=(a,b,t)=>a+(b-a)*t,rand=(a,b)=>mix(a,b,R());
const modes=[
 {name:'Arcane Spellcasting',short:'Spells',glyph:'✧',instruction:'Drag to rotate. Tap to release its light.'},
 {name:'Ember Phoenix',short:'Phoenix',glyph:'♨',instruction:'Drag to orbit. Tap to ignite its wings.'},
 {name:'Mystic Orb',short:'Orb',glyph:'◉',instruction:'Touch to awaken the aether. Drag to rotate.'},
 {name:'Arcane Portal',short:'Portal',glyph:'◎',instruction:'Touch the gateway to unlock another realm.'},
 {name:'Wizard’s Observatory',short:'Stars',glyph:'✦',instruction:'Drag through the stars. Tap a star to link it.'},
 {name:'Spirit Guardian',short:'Guardian',glyph:'◇',instruction:'Summon a celestial guardian. Drag to explore its form.'},
 {name:'Event Horizon',short:'Black Hole',glyph:'◌',instruction:'Drag to orbit. Tap to feed the singularity.'},
 {name:'Elemental Orb',short:'Elements',glyph:'✺',instruction:'Choose an element. Tap to release its energy.'}];
const classic=[0,2,3,4], expanded=[...classic,1,5,6,7];
let edition=4, guardian=0, element=0;
const elements=[['Fire','#ff8b38'],['Water','#41d5ff'],['Lightning','#c0a9ff'],['Aether','#80ffd5']];
const palettes=[['#fadca6','#e8ad55','#fff8d9','#e8c58e'],['#ffab42','#ff642a','#fff1bc','#e64c28'],['#a5dfff','#a890fa','#ebfcff','#658cfd'],['#98ffd7','#4ec7a3','#f5f9cf','#7a9bf8'],['#99b9ff','#bca4fa','#ffdfad','#6b83be'],['#a9eaff','#56b9ff','#ecfdff','#87aaff'],['#ffb95f','#ed722d','#fff3c1','#d486f8'],['#ffac53','#ff7b43','#fff8dc','#fbc46d']];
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
 program=gl.createProgram();gl.attachShader(program,shader(gl.VERTEX_SHADER,'attribute vec2 aPos; attribute float aSize; attribute vec4 aColor; varying vec4 vCol; varying float vSize; void main(){gl_Position=vec4(aPos,0.,1.);gl_PointSize=aSize;vCol=aColor;vSize=aSize;}'));gl.attachShader(program,shader(gl.FRAGMENT_SHADER,'precision mediump float; varying vec4 vCol; varying float vSize; void main(){vec2 p=(gl_PointCoord-.5)*2.; float r=length(p); if(r>1.)discard; float core=exp(-r*r*10.5); float halo=exp(-r*r*3.5)*.37; float cross=(exp(-abs(p.x)*35.-abs(p.y)*3.6)+exp(-abs(p.y)*35.-abs(p.x)*3.6))*.44*smoothstep(10.,20.,vSize); float a=min(1.,(core+halo+cross)*(1.-smoothstep(.72,1.,r))*vCol.a); vec3 hot=mix(vCol.rgb,vec3(1.),core*.55); gl_FragColor=vec4(hot*a,a);}'));gl.linkProgram(program);if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program));gl.useProgram(program);buffer=gl.createBuffer();attrs=['aPos','aSize','aColor'].map(k=>gl.getAttribLocation(program,k));gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE);gl.disable(gl.DEPTH_TEST);
}catch(e){fallback()}else fallback();
const MAX=40000, fields=new Float32Array(MAX*7), dots=[], stars=[], floor=[], sprites=new Map();
function sprite(c,flare=false){const key=((Math.round(c[0]*15)<<8)|(Math.round(c[1]*15)<<4)|Math.round(c[2]*15))+(flare?4096:0);if(sprites.has(key))return sprites.get(key);const cv=document.createElement('canvas');cv.width=cv.height=48;const z=cv.getContext('2d'),g=z.createRadialGradient(24,24,0,24,24,24),rgb=c.map(v=>Math.round(v*255)).join(',');g.addColorStop(0,'rgba(255,255,248,1)');g.addColorStop(.10,'rgba('+rgb+',1)');g.addColorStop(.26,'rgba('+rgb+',.72)');g.addColorStop(.52,'rgba('+rgb+',.23)');g.addColorStop(.78,'rgba('+rgb+',.09)');g.addColorStop(1,'rgba('+rgb+',0)');z.fillStyle=g;z.fillRect(0,0,48,48);if(flare){z.globalCompositeOperation='lighter';for(let vertical of [false,true]){z.save();z.translate(24,24);if(vertical)z.rotate(PI/2);let g=z.createLinearGradient(-22,0,22,0);g.addColorStop(0,'rgba('+rgb+',0)');g.addColorStop(.43,'rgba('+rgb+',.55)');g.addColorStop(.5,'rgba(255,255,248,.95)');g.addColorStop(.57,'rgba('+rgb+',.55)');g.addColorStop(1,'rgba('+rgb+',0)');z.fillStyle=g;z.beginPath();z.moveTo(-22,0);z.lineTo(0,-1.8);z.lineTo(22,0);z.lineTo(0,1.8);z.closePath();z.fill();z.restore()}}sprites.set(key,cv);return cv}
let count=0;
function add(x,y,size,c,a){if(x<-50||x>W+50||y<-50||y>H+50||a<.015)return;
 if(gl){if(count>=MAX)return;let j=count++*7;fields[j]=x/W*2-1;fields[j+1]=1-y/H*2;fields[j+2]=Math.max(1,size*dpr);fields[j+3]=c[0];fields[j+4]=c[1];fields[j+5]=c[2];fields[j+6]=a}
 else if(ctx){if(size<3.0){ctx.globalAlpha=Math.min(1,a*1.75);ctx.fillStyle=c.css||(c.css='rgb('+c.map(v=>Math.round(v*255)).join(',')+')');ctx.fillRect(x-size*.22,y-size*.22,Math.max(1.05,size*.64),Math.max(1.05,size*.64))}else{ctx.globalAlpha=Math.min(1,a*1.65);ctx.drawImage(sprite(c,size>14),x-size/2,y-size/2,size,size)}}}
function begin(){count=0;if(gl){gl.viewport(0,0,renderCanvas.width,renderCanvas.height);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT)}else if(ctx){ctx.globalAlpha=1;ctx.globalCompositeOperation='source-over';ctx.clearRect(0,0,W,H);ctx.globalCompositeOperation='lighter'}}
function finish(){if(gl){gl.bindBuffer(gl.ARRAY_BUFFER,buffer);gl.bufferData(gl.ARRAY_BUFFER,fields.subarray(0,count*7),gl.DYNAMIC_DRAW);for(let k=0;k<3;k++){gl.enableVertexAttribArray(attrs[k]);gl.vertexAttribPointer(attrs[k],[2,1,4][k],gl.FLOAT,false,28,[0,8,12][k])}gl.drawArrays(gl.POINTS,0,count)}else if(ctx){ctx.globalAlpha=1;ctx.globalCompositeOperation='source-over'}}
const normal=()=> (R()+R()+R()+R()-2);
function disk(r){let a=R()*TAU,rad=Math.sqrt(R())*r;return [C(a)*rad,S(a)*rad]}
function segment(x1,y1,x2,y2,k){const f=R();return [mix(x1,x2,f)+normal()*k,mix(y1,y2,f)+normal()*k]}
function poly(n,r,angle,k){let i=Math.floor(R()*n);return segment(C(i*TAU/n+angle)*r,S(i*TAU/n+angle)*r,C((i+1)*TAU/n+angle)*r,S((i+1)*TAU/n+angle)*r,k)}
// Original volumetric particle creatures; ellipsoids, tapered curved bones and feather/fin membranes.
function ellipsoid(cx,cy,cz,ax,ay,az,tilt=0){
 let h=rand(-1,1),a=R()*TAU,r=Math.sqrt(1-h*h),v=R()<.72?rand(.82,1):Math.cbrt(R()),x=ax*r*C(a)*v,y=ay*h*v,z=az*r*S(a)*v;
 return [cx+x*C(tilt)-y*S(tilt),cy+x*S(tilt)+y*C(tilt),cz+z];
}
function limb(path,r0,r1){
 let k=Math.min(path.length-2,Math.floor(R()*(path.length-1))),f=R(),a=path[k],b=path[k+1],x=mix(a[0],b[0],f),y=mix(a[1],b[1],f),z=mix(a[2],b[2],f),rr=mix(r0,r1,(k+f)/(path.length-1)),p=R()*TAU,dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy)||1,rad=rr*Math.sqrt(R());
 return [x-dy/l*C(p)*rad,y+dx/l*C(p)*rad,z+S(p)*rad];
}
function curve(p0,p1,p2,p3,u){let v=1-u;return p0.map((p,i)=>v*v*v*p+3*v*v*u*p1[i]+3*v*u*u*p2[i]+u*u*u*p3[i])}
function plume(p0,p1,p2,p3,w,depth=.07){
 let u=R(),p=curve(p0,p1,p2,p3,u),q=curve(p0,p1,p2,p3,Math.min(1,u+.015)),dx=q[0]-p[0],dy=q[1]-p[1],l=Math.hypot(dx,dy)||1,v=rand(-1,1)*w*Math.pow(S(PI*u),.85),z=normal()*depth;
 return [p[0]-dy/l*v,p[1]+dx/l*v,p[2]+z];
}
function deer(){
 let k=R(),s=R()<.5?-1:1;
 if(k<.32)return ellipsoid(-.38,-.12,0,1.13,.51,.37,.05);
 if(k<.43)return ellipsoid(.57,.1,0,.38,.54,.32,-.24);
 if(k<.53)return limb([[.48,.05,0],[.71,.54,0],[.99,1.02,0]],.31,.16);
 if(k<.61)return ellipsoid(1.1,1.07,0,.38,.235,.21,-.12);
 if(k<.65)return ellipsoid(1.41,.97,0,.20,.14,.15,-.1);
 if(k<.69)return plume([1.02,1.16,s*.10],[.91,1.31,s*.23],[.68,1.38,s*.36],[.57,1.3,s*.43],.105,.045);
 if(k<.86){let front=R()<.5,z=s*.23;return front?limb([[.47,-.28,z],[.51,-.74,z],[.42,-1.03,z],[.48,-1.51,z]],.115,.065):limb([[-1.05,-.23,z],[-1.21,-.60,z],[-.93,-.89,z],[-1.08,-1.16,z],[-.99,-1.51,z]],.16,.07)}
 if(k<.98){let z=s*.17,base=[[1.01,1.22,z],[.88,1.48,s*.28],[.68,1.71,s*.38],[.46,1.94,s*.50],[.2,2.08,s*.63]],branches=[base,[[.85,1.51,s*.29],[1.04,1.71,s*.39],[1.16,1.94,s*.43]],[[.69,1.70,s*.38],[.80,1.94,s*.48],[.78,2.17,s*.53]],[[.47,1.92,s*.50],[.39,2.16,s*.61],[.23,2.31,s*.68]],[[.32,2.01,s*.57],[.02,2.16,s*.75],[-.2,2.13,s*.83]]];return limb(branches[Math.floor(R()*branches.length)],.056,.014)}
 return plume([-1.43,.12,0],[-1.68,.26,0],[-1.79,.37,0],[-1.72,.48,0],.12,.08);
}
function whale(){
 let k=R(),s=R()<.5?-1:1;
 if(k<.76){let x=rand(-2.15,2.17),u=(x+2.15)/4.32,rr=Math.pow(S(PI*u),.65)*(.37+.45*u),a=R()*TAU,r=R()<.75?rand(.83,1):Math.sqrt(R());return [x,-.05+rr*S(a)*r+.16*S(PI*u),rr*.87*C(a)*r]}
 if(k<.86){let u=R(),v=rand(-1,1),root=[-1.95,-.03,0],tip=[-2.73,.05+v*.11,s*1.17],p=curve(root,[-2.25,-.02,s*.38],[-2.18,.02,s*.85],tip,u);return [p[0]+v*.26*S(PI*u),p[1]+normal()*.045,p[2]]}
 if(k<.96)return plume([.72,-.32,s*.37],[.32,-.74,s*.61],[-.30,-.92,s*.79],[-.94,-.83,s*.99],.18,.045);
 return plume([-.79,.34,0],[-.99,.55,0],[-1.19,.61,0],[-1.35,.38,0],.11,.04);
}
function phoenix(){
 let k=R(),s=R()<.5?-1:1;
 if(k<.17)return ellipsoid(0,-.02,0,.25,.64,.21,.04);
 if(k<.23)return ellipsoid(0,.72,0,.19,.24,.17,-.1);
 if(k<.26)return plume([0,.8,0],[.04,.99,0],[.12,1.1,0],[.20,1.04,.02],.09,.04);
 if(k<.76){let i=Math.floor(R()*12),u=i/11,root=[s*(.18+u*.82),.15+u*.65,-.02],tip=[s*(.88+u*1.96),-.05+u*1.65,.10+u*.12];return plume(root,[s*(.86+u*.9),.45+u*.75,-.18], [tip[0]*.92,tip[1]-.40,.06],tip,.11+.035*(1-u),.055)}
 if(k<.93){let u=rand(-1,1);return plume([0,-.35,0],[u*.36,-1.06,.12],[u*1.04,-1.46,-.18],[u*1.35,-2.09,.25],.095,.07)}
 let a=R()*TAU,r=rand(1.0,2.95);return [C(a)*r,S(a)*r*.75,normal()*.7];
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
 }else if(m===1){return phoenix();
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
 }else if(m===5){return guardian===0?deer():whale();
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
function project(x,y,z){const angle=ry+(mode===0||mode===1||mode===3||mode===5||mode===6?S(spin*2)*.32:spin),cy=C(angle),sy=S(angle),cx=C(rx),sx=S(rx),xx=x*cy+z*sy,zz=z*cy-x*sy,yy=y*cx-zz*sx,zzz=y*sx+zz*cx, f=7/(7-zzz);const scale=Math.min(W*.17,H*(immersion?.19:.156))*zoom*(mode===5&&guardian===1?1.15:1);return [W*.5+xx*scale*f,H*(immersion?.50:.41)-yy*scale*f,f]}
function resize(){W=app.clientWidth||innerWidth;H=app.clientHeight||innerHeight;dpr=Math.min(devicePixelRatio||1,quality==='lite'?1:quality==='high'?1.7:1.25);renderCanvas.width=Math.round(W*dpr);renderCanvas.height=Math.round(H*dpr);if(ctx)ctx.setTransform(dpr,0,0,dpr,0,0);trace.width=Math.round(W*dpr);trace.height=Math.round(H*dpr);pen.setTransform(dpr,0,0,dpr,0,0)}
function message(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,1900)}
function setAccent(color){accent=hex(color);accentMix=1}
function burst(x=W/2,y=H*.41,col=palettes[mode][0],power=1){const rgb=hex(col);for(let j=0;j<(gl?260:140)*power;j++){let a=R()*TAU,v=rand(24,280)*power;sparks.push({x,y,vx:C(a)*v,vy:S(a)*v,r:rand(2,7),life:rand(.5,1.8),max:1.8,c:rgb})}if(sparks.length>1250)sparks.splice(0,sparks.length-1250);energy=1}
function cast(i,x,y){let s=spells[i];setAccent(s[2]);burst(x,y,s[2]);message(s[0]);chime(270+i*110)}
function ignite(){setAccent('#ff9d47');burst(W/2,H*(immersion?.5:.41),'#ffbd63',1.4);message('Phoenix awakened');chime(480)}
function summon(i){guardian=i;retarget();setAccent(i?'#a5bfff':'#89e7ff');burst(W/2,H*(immersion?.5:.41),i?'#a5bfff':'#89e7ff',.75);renderContext();message(i?'Celestial Whale':'Silver Stag');chime(390)}
function feed(){burst(W/2,H*(immersion?.5:.41),'#eeb66a',.65);energy=1.5;message('Energy absorbed');chime(210)}
function chooseElement(i){element=i;setAccent(elements[i][1]);burst(W/2,H*(immersion?.5:.41),elements[i][1],1.1);renderContext();message(elements[i][0]);chime(440+i*75)}
function awaken(){setAccent(aura[orbHue]);burst(W/2,H*(immersion?.5:.41),aura[orbHue],1.1);message('Aether awakened');chime(490)}
function openPortal(i){realm=i===undefined?(opened?(realm+1)%4:0):i;opened=true;setAccent(realms[realm][1]);burst(W/2,H*(immersion?.5:.41),realms[realm][1]);message(realms[realm][0]);renderContext();chime(340)}
function switchMode(n,quiet=false){mode=expanded.includes(n)?n:0;zoomTo=1;rxTo=ryTo=0;spin=0;energy=.45;accent=null;accentMix=0;if(mode===7)setAccent(elements[element][1]);opened=false;page=0;turn=0;linked=[];retarget();makeNodes();$('heading').textContent=modes[mode].name;$('instruction').textContent=modes[mode].instruction;app.style.setProperty('--aura',wash[mode]);document.querySelectorAll('[data-mode]').forEach(b=>{let yes=+b.dataset.mode===mode;b.classList.toggle('selected',yes);b.setAttribute('aria-pressed',String(yes))});renderContext();if(!quiet){message(modes[mode].name);chime(260+mode*70)}}
function contextButton(label,fn,selected=false){for(let id of ['context','menuContext']){let b=document.createElement('button');b.textContent=label;b.onclick=()=>{fn();if(id==='menuContext')menu(false)};if(selected)b.classList.add('selected');$(id).appendChild(b)}}
function renderContext(){ $('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';$('context').replaceChildren();$('menuContext').replaceChildren();if(mode===0)spells.forEach((s,i)=>contextButton(s[1],()=>cast(i)));if(mode===1)contextButton('Ignite',ignite);if(mode===5){contextButton('Silver Stag',()=>summon(0),guardian===0);contextButton('Celestial Whale',()=>summon(1),guardian===1)}if(mode===6)contextButton('Feed energy',feed);if(mode===7)elements.forEach((e,i)=>contextButton(e[0],()=>chooseElement(i),i===element));if(mode===2){contextButton('Awaken',awaken);contextButton('Change aura',()=>{orbHue=(orbHue+1)%4;awaken()})}if(mode===3){realms.forEach((r,i)=>contextButton(r[0],()=>openPortal(i),opened&&realm===i));if(opened)contextButton('Close portal',()=>{opened=false;accentMix=0;renderContext()})}if(mode===4){contextButton('Clear constellation',()=>{linked=[];message('Constellation cleared')});contextButton(auto?'Pause orbit':'Resume orbit',()=>{auto=!auto;renderContext()})}}
function colorFor(d){return PAL[mode][d.c]}
function animate(now){requestAnimationFrame(animate);let dt=Math.min((now-prev)/1000||.016,.1);prev=now;t+=dt;if(auto)orbitTime+=dt;energy*=Math.exp(-dt*1.55);turn=Math.max(0,turn-dt*1.2);accentMix=Math.max(mode===3&&opened?.8:mode===7&&accent?1:mode===2&&accent?.44:0,accentMix-dt*.22);morph=Math.min(1,morph+dt*.62);zoom=mix(zoom,zoomTo,.09);rx=mix(rx,rxTo,.075);ry=mix(ry,ryTo,.075);if(auto&&pointers.size===0)spin+=dt*(mode===4?.085:.029);begin();
 const pal=mode===7?[hex(elements[element][1]),hex(elements[element][1]),[.94,.98,1],hex(elements[element][1])]:PAL[mode], strength=energy*.7, cx=W*.5,cy=H*(immersion?.5:.41);const sparkPal=pal.map(col=>accent&&accentMix>0?[mix(col[0],accent[0],accentMix*.72),mix(col[1],accent[1],accentMix*.72),mix(col[2],accent[2],accentMix*.72)]:col);
 for(let s of stars){let x=((s.x+S(t*.035+s.p)*.013+1)%1)*W,y=((s.y+C(t*.023+s.p)*.014+1)%1)*H;if(mode===6&&Math.hypot(x-cx,y-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(x,y,s.s*radiance,pal[s.c],s.a*(.85+.4*S(t*s.s*.26+s.p)))}
 for(let p of floor){if(mode===5&&guardian===1)continue;let q=project(p.x,p.y,p.z);if(mode===6&&Math.hypot(q[0]-cx,q[1]-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.83)continue;add(q[0],q[1],p.s*q[2]*radiance,pal[p.c],p.a*(.85+.35*S(t+p.phase)))}
 const drift=mode===3?.065:mode===2?.075:.034, angle=orbitTime*(mode===3?.33:mode===4?.09:mode===0?.035:0);
 const ca=C(angle),sa=S(angle), touch=pointer&&pointers.size>0?pointer:null;
 for(let d of dots){let spring=1-Math.exp(-dt*(4.5+4*morph));d.x=mix(d.x,d.tx,spring);d.y=mix(d.y,d.ty,spring);d.z=mix(d.z,d.tz,spring);
  let wave=S(t*d.f+d.phase),x=d.x+wave*drift,y=d.y+C(t*d.f*.73+d.phase)*drift,z=d.z+S(t*.65+d.phase)*drift;
  if(mode===0||mode===3){let xx=x*ca-y*sa;y=x*sa+y*ca;x=xx}
  if(mode===2||mode===7){let a=orbitTime*.10+d.c*.018,xx=x*C(a)-z*S(a);z=x*S(a)+z*C(a);x=xx;let scale=1+.035*S(t*1.6+d.phase)+strength*.16;x*=scale;y*=scale;z*=scale}
  if(mode===1){let f=clamp(Math.abs(x)/2.9,0,1),a=S(orbitTime*1.8)*f;z+=a*.54;y+=S(orbitTime*1.8+.5)*f*.22;y+=.08*S(t*1.5);if(d.y<-.6){x+=S(t*2+d.y)*.1;y-=strength*.1}}
  if(mode===5){if(guardian===1){let f=clamp((.65-x)/3.4,0,1);y+=.31*f*f*S(orbitTime*2.4+x*.8);z+=.2*f*S(orbitTime*1.7+x);y+=.09*S(t*.75);if(Math.abs(z)>.45&&x>-.95)y+=.11*S(t*2)*Math.abs(z)}else{y+=.045*S(orbitTime*1.2);if(y>1.3)z+=.02*S(t*1.8+y)}}
  if(mode===6){let rr=Math.hypot(x,z);if(Math.abs(y)<.28&&rr>.78){let a=orbitTime*(.29+1.05/(rr+.3)),xx=x*C(a)-z*S(a);z=x*S(a)+z*C(a);x=xx;let pull=1-strength*.22;x*=pull;z*=pull;}let yy=y*.8-z*.6;z=y*.6+z*.8;y=yy;}
  if(mode===7){let a=orbitTime*1.1+Math.atan2(z,x),f=element===0?.14:element===1?.075:element===2?.16:.06;let pulse=1+f*S(a*3+d.phase+t*2);x*=pulse;y*=pulse;z*=pulse;}
  if(mode===3&&opened){let rr=Math.hypot(x,y);if(rr<1.55){let a=angle*2.2+rr*1.1,xx=x*C(a)-y*S(a);y=x*S(a)+y*C(a);x=xx;z-=.6*(1-rr/1.55)}}
  if(mode===4){let xx=x*ca-z*sa;z=x*sa+z*ca;x=xx}
  let q=project(x,y,z),px=q[0],py=q[1];if(mode===6&&Math.hypot(px-cx,py-cy)<Math.min(W*.17,H*(immersion?.19:.156))*zoom*.70)continue;if(touch){let dx=px-touch.x,dy=py-touch.y,ds=Math.hypot(dx,dy)||1,f=Math.exp(-ds*ds/(mode===2?12500:8000));let dir=mode===4||mode===6?-1:1;d.vx=mix(d.vx,dir*dx/ds*f*(42+strength*25),.15);d.vy=mix(d.vy,dir*dy/ds*f*(42+strength*25),.15)}else{d.vx*=.91;d.vy*=.91}
  px+=d.vx;py+=d.vy;
  let shimmer=.5+.5*S(d.phase+t*d.f*2.4),twinkle=shimmer*shimmer*shimmer;let alpha=d.a*(.78+.55*twinkle)*(0.78+q[2]*.25)*(1+strength*.48)*radiance,size=d.s*q[2]*(1.12+.34*twinkle+strength*.17)*radiance;
  let col=sparkPal[d.c];add(px,py,size,col,alpha);if(d.s>8&&d.a>.75)add(px,py,size*(1.75+.5*twinkle),col,alpha*(.12+.20*twinkle));
 }
 if(mode===4){for(const n of nodes){let q=project(n.x,n.y,n.z);n.p=q;let selected=linked.includes(n);add(q[0],q[1],selected?20:13,selected?pal[2]:pal[0],.95);add(q[0],q[1],selected?35:24,pal[2],.25)}}
 for(let j=sparks.length-1;j>=0;j--){let s=sparks[j];s.life-=dt;if(s.life<=0){sparks.splice(j,1);continue}s.x+=s.vx*dt;s.y+=s.vy*dt;s.vx*=.99;s.vy*=.99;s.vy-=dt*7;add(s.x,s.y,s.r,s.c,Math.min(1,s.life/s.max)*.86)}
 finish();pen.clearRect(0,0,W,H);if(mode===4&&linked.length>1){pen.beginPath();linked.forEach((n,i)=>i?pen.lineTo(n.p[0],n.p[1]):pen.moveTo(n.p[0],n.p[1]));pen.strokeStyle='#deb8729c';pen.lineWidth=1;pen.shadowColor='#ffc46c';pen.shadowBlur=8;pen.stroke();pen.shadowBlur=0}

}
let moved=false,pinched=false;
trace.addEventListener('pointerdown',e=>{trace.setPointerCapture(e.pointerId);pointer={x:e.clientX,y:e.clientY};pointers.set(e.pointerId,pointer);if(pointers.size===1){startPoint=pointer;moved=false;pinched=false}else if(pointers.size===2){let a=[...pointers.values()];pinch=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);pinched=true}});
trace.addEventListener('pointermove',e=>{if(!pointers.has(e.pointerId))return;let old=pointers.get(e.pointerId),p={x:e.clientX,y:e.clientY};pointer=p;pointers.set(e.pointerId,p);if(pointers.size===2){let a=[...pointers.values()],d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);if(pinch>0)zoomTo=clamp(zoomTo*d/pinch,.6,2.1);pinch=d;return}if(pinched)return;let dx=p.x-old.x,dy=p.y-old.y;if(startPoint&&Math.hypot(p.x-startPoint.x,p.y-startPoint.y)>14)moved=true;ryTo+=dx*.007;rxTo=clamp(rxTo+dy*.006,-1.2,1.2)});
function end(e){if(!pointers.has(e.pointerId))return;pointers.delete(e.pointerId);if(pointers.size)return;pointer=null;if(!pinched&&e.type!=='pointercancel'){if(!moved){if(mode===0)cast(3,e.clientX,e.clientY);if(mode===1)ignite();if(mode===5){burst(e.clientX,e.clientY,guardian?'#acc5ff':'#a5edff',.8);chime(360)}if(mode===6)feed();if(mode===7)chooseElement(element);if(mode===2)awaken();if(mode===3)openPortal();if(mode===4){let best=null,min=75;for(let n of nodes){if(!n.p||typeof n.p==='number')continue;let d=Math.hypot(n.p[0]-e.clientX,n.p[1]-e.clientY);if(d<min){min=d;best=n}}if(best&&!linked.includes(best)){linked.push(best);burst(best.p[0],best.p[1],palettes[4][2],.35);message(linked.length+' stars linked')}else burst(e.clientX,e.clientY,palettes[4][0],.3)}}}startPoint=null;pinched=false}
trace.addEventListener('pointerup',end);trace.addEventListener('pointercancel',end);trace.addEventListener('wheel',e=>{e.preventDefault();zoomTo=clamp(zoomTo*Math.exp(-e.deltaY*.001),.6,2.1)},{passive:false});
function chime(f){if(muted)return;try{audioCtx??=new (window.AudioContext||window.webkitAudioContext)();if(audioCtx.state==='suspended')audioCtx.resume();let at=audioCtx.currentTime,n=audioCtx.createBuffer(1,Math.floor(audioCtx.sampleRate*.42),audioCtx.sampleRate),b=n.getChannelData(0);for(let j=0;j<b.length;j++){let t=j/b.length;b[j]=(R()*2-1)*Math.sin(t*PI)*Math.pow(1-t,2)}let src=audioCtx.createBufferSource(),filter=audioCtx.createBiquadFilter(),gain=audioCtx.createGain();src.buffer=n;filter.type='bandpass';filter.frequency.setValueAtTime(f*2,at);filter.frequency.exponentialRampToValueAtTime(f*4,at+.4);gain.gain.value=.22;src.connect(filter);filter.connect(gain);gain.connect(audioCtx.destination);src.start()}catch(_){}}
function toggleSound(){muted=!muted;$('sound').classList.toggle('active',!muted);$('sound').setAttribute('aria-label',muted?'Enable sound':'Mute sound');$('soundGlyph').textContent=muted?'♫':'♪';$('soundMenu').textContent=muted?'Enable sound':'Mute sound';if(!muted)chime(440);message(muted?'Sound off':'Sound on')}
function menu(show){$('menuPanel').hidden=!show;$('menu').setAttribute('aria-expanded',String(show))}
function nativeFS(){return document.fullscreenElement||document.webkitFullscreenElement}
function setImmersion(yes){immersion=yes;app.classList.toggle('immersive',yes);$('fullscreen').setAttribute('aria-label',yes?'Exit fullscreen':'Enter fullscreen');$('fullMenu').textContent=yes?'Exit fullscreen':'Enter fullscreen';menu(false);resize()}
function fullscreen(){if(immersion){let f=document.exitFullscreen||document.webkitExitFullscreen;if(nativeFS()&&f)try{Promise.resolve(f.call(document)).catch(()=>{})}catch(_){}setImmersion(false);return}setImmersion(true);let f=app.requestFullscreen||app.webkitRequestFullscreen;if(f)try{Promise.resolve(f.call(app)).catch(()=>message('Immersive view · native fullscreen unavailable'))}catch(_){message('Immersive view · native fullscreen unavailable')}}
function buildNavigation(){for(let id of ['modebar','menuModes'])$(id).replaceChildren();(edition===3?classic:expanded).forEach(i=>{let m=modes[i];for(let [id,full] of [['modebar',false],['menuModes',true]]){let b=document.createElement('button');b.dataset.mode=i;b.setAttribute('aria-pressed','false');let s=document.createElement('span');s.className='glyph';s.textContent=m.glyph;b.append(s,document.createTextNode(full?' '+m.name:m.short));b.onclick=()=>{switchMode(i);menu(false)};$(id).appendChild(b)}});$('edition3').classList.toggle('selected',edition===3);$('edition4').classList.toggle('selected',edition===4);app.classList.toggle('classic',edition===3)}
function setEdition(e){edition=e;buildNavigation();switchMode((e===3?classic:expanded).includes(mode)?mode:0,true);message('ARCANA V'+e);menu(false)}
$('edition3').onclick=()=>setEdition(3);$('edition4').onclick=()=>setEdition(4);buildNavigation();
$('menu').onclick=()=>menu($('menuPanel').hidden);$('closeMenu').onclick=()=>menu(false);$('home').onclick=e=>{e.preventDefault();switchMode(0)};$('sound').onclick=toggleSound;$('soundMenu').onclick=toggleSound;$('fullscreen').onclick=fullscreen;$('fullMenu').onclick=fullscreen;$('reset').onclick=()=>{switchMode(mode,true);message('Realm restored');menu(false)};
document.querySelectorAll('[data-quality]').forEach(b=>b.onclick=()=>{quality=b.dataset.quality;document.querySelectorAll('[data-quality]').forEach(q=>q.classList.toggle('selected',q===b));populate();resize();message(quality+' quality')});
$('radiance').addEventListener('input',e=>{radiance=Number(e.target.value)/100;$('radianceValue').textContent=e.target.value+'%';app.style.setProperty('--radiance',radiance)});
$('rotate').onclick=()=>{auto=!auto;$('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';renderContext()};
['fullscreenchange','webkitfullscreenchange'].forEach(event=>document.addEventListener(event,()=>{if(!nativeFS()&&immersion)setImmersion(false)}));window.addEventListener('resize',resize);window.addEventListener('blur',()=>{pointers.clear();pointer=null;startPoint=null});window.addEventListener('keydown',e=>{if(e.key==='Escape'){if(!$('menuPanel').hidden)menu(false);else if(immersion)fullscreen()}if(/^[1-8]$/.test(e.key)){let m=(edition===3?classic:expanded)[+e.key-1];if(m!==undefined)switchMode(m)}});
canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();fallback();populate();makeBackground();resize()});
populate();makeBackground();switchMode(0,true);for(const d of dots){d.x=d.tx;d.y=d.ty;d.z=d.tz;}morph=1;resize();requestAnimationFrame(animate);
})();

