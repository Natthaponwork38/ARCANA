(() => {
'use strict';
const $=id=>document.getElementById(id), app=$('app'), world=$('world'), trace=$('trace'), pen=trace.getContext('2d');
const PI=Math.PI,TAU=PI*2,S=Math.sin,C=Math.cos,R=Math.random,clamp=(x,a,b)=>Math.max(a,Math.min(b,x)),mix=(a,b,t)=>a+(b-a)*t,rand=(a,b)=>mix(a,b,R());
const modes=[
 {name:'Arcane Spellcasting',short:'Spells',glyph:'✧',instruction:'Drag to rotate. Tap to release its light.'},
 {name:'Enchanted Grimoire',short:'Grimoire',glyph:'❖',instruction:'Touch either page to turn it. Drag to explore.'},
 {name:'Mystic Orb',short:'Orb',glyph:'◉',instruction:'Touch to awaken the aether. Drag to rotate.'},
 {name:'Arcane Portal',short:'Portal',glyph:'◎',instruction:'Touch the gateway to unlock another realm.'},
 {name:'Wizard’s Observatory',short:'Stars',glyph:'✦',instruction:'Drag through the stars. Tap a star to link it.'}];
const palettes=[['#fadca6','#e8ad55','#fff8d9','#e8c58e'],['#ffdeb0','#d99657','#fff1ce','#bda3db'],['#a5dfff','#a890fa','#ebfcff','#658cfd'],['#98ffd7','#4ec7a3','#f5f9cf','#7a9bf8'],['#99b9ff','#bca4fa','#ffdfad','#6b83be']];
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
function target(m,i){
 let a=R()*TAU,b=R()*TAU,r=R(),x=0,y=0,z=0,kind=R();
 if(m===0){ // concentric seal with woven geometry, luminous gold script, and orbiting embers
  if(kind<.34){let rings=[1.24,1.4,1.63,2.02,2.19];let rr=rings[Math.floor(R()*rings.length)]+normal()*.018;x=C(a)*rr;y=S(a)*rr;z=normal()*.07}
  else if(kind<.62){let k=R()<.58?3:6;[x,y]=poly(k,1.38,R()<.5?PI/2:-PI/2,.015);z=normal()*.05}
  else if(kind<.82){let q=Math.floor(R()*36)*TAU/36,rr=1.82+normal()*.06;let u=R()<.5?normal()*.045:0;x=C(q)*rr-S(q)*u;y=S(q)*rr+C(q)*u;z=normal()*.07}
  else if(kind<.91){let rr=Math.pow(R(),1.8)*.65;x=C(a)*rr;y=S(a)*rr;z=normal()*.22}
  else {let rr=rand(2.2,2.85);x=C(a)*rr;y=S(a)*rr;z=normal()*.5}
 }else if(m===1){ // open pages of shimmering ink, no solid mesh
  let side=R()<.5?-1:1,u=rand(.06,1.96),v=rand(-1.18,1.18);
  if(kind<.42){let edge=Math.floor(R()*4);if(edge===0)u=.05+normal()*.023;if(edge===1)u=1.98+normal()*.023;if(edge===2)v=1.18+normal()*.022;if(edge===3)v=-1.18+normal()*.022;z=normal()*.025}
  else if(kind<.63){let line=Math.floor(R()*12);v=-.93+line*.16+normal()*.012;u=rand(.24,1.77);if(line>3&&line<9)u=R()<.5?rand(.24,.51):rand(1.48,1.77)}
  else if(kind<.86){let rr=R()<.44?.61:.49;let xx=C(a)*rr,yy=S(a)*rr;if(rr<.55&&page===1){let pts=[[-.2,.50],[.10,.12],[-.13,.08],[.26,-.52]],k=Math.floor(R()*3);[xx,yy]=segment(...pts[k],...pts[k+1],.014)}else if(rr<.55&&page===2){let q=R()*TAU*2.3;let rr2=.04+q*.034;xx=C(q)*rr2;yy=S(q)*rr2}else if(rr<.55&&page===3){let k=Math.floor(R()*10),a1=k*TAU/10+PI/2,a2=(k+1)*TAU/10+PI/2,r1=k%2?.22:.52,r2=k%2?.52:.22;[xx,yy]=segment(C(a1)*r1,S(a1)*r1,C(a2)*r2,S(a2)*r2,.012)}u=1.03+xx+normal()*.012;v=.12+yy+normal()*.012}
  else{u=rand(.1,2.1);v=rand(-1.25,1.25);z=normal()*.22}
  x=side*u;y=v+.1*S(u*PI/2);z+=.32*S(u*PI/2)-.1*u;
 }else if(m===2){ // shell of flowing stardust, braided internal filaments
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
function project(x,y,z){const angle=ry+(mode===0||mode===1||mode===3?S(spin*2)*.32:spin),cy=C(angle),sy=S(angle),cx=C(rx),sx=S(rx),xx=x*cy+z*sy,zz=z*cy-x*sy,yy=y*cx-zz*sx,zzz=y*sx+zz*cx, f=7/(7-zzz);const scale=Math.min(W*.17,H*(immersion?.19:.156))*zoom;return [W*.5+xx*scale*f,H*(immersion?.50:.41)-yy*scale*f,f]}
function resize(){W=app.clientWidth||innerWidth;H=app.clientHeight||innerHeight;dpr=Math.min(devicePixelRatio||1,quality==='lite'?1:quality==='high'?1.7:1.25);renderCanvas.width=Math.round(W*dpr);renderCanvas.height=Math.round(H*dpr);if(ctx)ctx.setTransform(dpr,0,0,dpr,0,0);trace.width=Math.round(W*dpr);trace.height=Math.round(H*dpr);pen.setTransform(dpr,0,0,dpr,0,0)}
function message(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,1900)}
function setAccent(color){accent=hex(color);accentMix=1}
function burst(x=W/2,y=H*.41,col=palettes[mode][0],power=1){const rgb=hex(col);for(let j=0;j<(gl?260:140)*power;j++){let a=R()*TAU,v=rand(24,280)*power;sparks.push({x,y,vx:C(a)*v,vy:S(a)*v,r:rand(2,7),life:rand(.5,1.8),max:1.8,c:rgb})}if(sparks.length>1250)sparks.splice(0,sparks.length-1250);energy=1}
function cast(i,x,y){let s=spells[i];setAccent(s[2]);burst(x,y,s[2]);message(s[0]);chime(270+i*110)}
function turnPage(dir){page=(page+dir+4)%4;turn=1;setAccent(spells[page][2]);retarget();message(spells[page][0]+' · Page '+(page+1));renderContext();chime(420)}
function awaken(){setAccent(aura[orbHue]);burst(W/2,H*(immersion?.5:.41),aura[orbHue],1.1);message('Aether awakened');chime(490)}
function openPortal(i){realm=i===undefined?(opened?(realm+1)%4:0):i;opened=true;setAccent(realms[realm][1]);burst(W/2,H*(immersion?.5:.41),realms[realm][1]);message(realms[realm][0]);renderContext();chime(340)}
function switchMode(n,quiet=false){mode=(n+5)%5;zoomTo=1;rxTo=ryTo=0;spin=0;energy=.45;accent=null;accentMix=0;opened=false;page=0;turn=0;linked=[];retarget();makeNodes();$('heading').textContent=modes[mode].name;$('instruction').textContent=modes[mode].instruction;app.style.setProperty('--aura',wash[mode]);document.querySelectorAll('[data-mode]').forEach(b=>{let yes=+b.dataset.mode===mode;b.classList.toggle('selected',yes);b.setAttribute('aria-pressed',String(yes))});renderContext();if(!quiet){message(modes[mode].name);chime(260+mode*70)}}
function contextButton(label,fn,selected=false){for(let id of ['context','menuContext']){let b=document.createElement('button');b.textContent=label;b.onclick=()=>{fn();if(id==='menuContext')menu(false)};if(selected)b.classList.add('selected');$(id).appendChild(b)}}
function renderContext(){ $('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';$('context').replaceChildren();$('menuContext').replaceChildren();if(mode===0)spells.forEach((s,i)=>contextButton(s[1],()=>cast(i)));if(mode===1){contextButton('Previous page',()=>turnPage(-1));contextButton('Invoke '+spells[page][0],()=>cast(page));contextButton('Next page',()=>turnPage(1))}if(mode===2){contextButton('Awaken',awaken);contextButton('Change aura',()=>{orbHue=(orbHue+1)%4;awaken()})}if(mode===3){realms.forEach((r,i)=>contextButton(r[0],()=>openPortal(i),opened&&realm===i));if(opened)contextButton('Close portal',()=>{opened=false;accentMix=0;renderContext()})}if(mode===4){contextButton('Clear constellation',()=>{linked=[];message('Constellation cleared')});contextButton(auto?'Pause orbit':'Resume orbit',()=>{auto=!auto;renderContext()})}}
function colorFor(d){return PAL[mode][d.c]}
function animate(now){requestAnimationFrame(animate);let dt=Math.min((now-prev)/1000||.016,.1);prev=now;t+=dt;if(auto)orbitTime+=dt;energy*=Math.exp(-dt*1.55);turn=Math.max(0,turn-dt*1.2);accentMix=Math.max(mode===3&&opened?.8:mode===2&&accent?.44:0,accentMix-dt*.22);morph=Math.min(1,morph+dt*.62);zoom=mix(zoom,zoomTo,.09);rx=mix(rx,rxTo,.075);ry=mix(ry,ryTo,.075);if(auto&&pointers.size===0)spin+=dt*(mode===4?.085:.029);begin();
 const pal=PAL[mode], strength=energy*.7, cx=W*.5,cy=H*(immersion?.5:.41);const sparkPal=pal.map(col=>accent&&accentMix>0?[mix(col[0],accent[0],accentMix*.72),mix(col[1],accent[1],accentMix*.72),mix(col[2],accent[2],accentMix*.72)]:col);
 for(let s of stars){let x=((s.x+S(t*.035+s.p)*.013+1)%1)*W,y=((s.y+C(t*.023+s.p)*.014+1)%1)*H;add(x,y,s.s*radiance,pal[s.c],s.a*(.85+.4*S(t*s.s*.26+s.p)))}
 for(let p of floor){let q=project(p.x,p.y,p.z);add(q[0],q[1],p.s*q[2]*radiance,pal[p.c],p.a*(.85+.35*S(t+p.phase)))}
 const drift=mode===3?.065:mode===2?.075:.034, angle=orbitTime*(mode===3?.33:mode===4?.09:mode===0?.035:0);
 const ca=C(angle),sa=S(angle), touch=pointer&&pointers.size>0?pointer:null;
 for(let d of dots){let spring=1-Math.exp(-dt*(4.5+4*morph));d.x=mix(d.x,d.tx,spring);d.y=mix(d.y,d.ty,spring);d.z=mix(d.z,d.tz,spring);
  let wave=S(t*d.f+d.phase),x=d.x+wave*drift,y=d.y+C(t*d.f*.73+d.phase)*drift,z=d.z+S(t*.65+d.phase)*drift;
  if(mode===0||mode===3){let xx=x*ca-y*sa;y=x*sa+y*ca;x=xx}
  if(mode===2){let a=orbitTime*.10+d.c*.018,xx=x*C(a)-z*S(a);z=x*S(a)+z*C(a);x=xx;let scale=1+.035*S(t*1.6+d.phase)+strength*.16;x*=scale;y*=scale;z*=scale}
  if(mode===1&&turn>0){let a=S(turn*PI)*(x>0?1:-.25);z+=Math.abs(x)*a*.7;x*=1-Math.abs(a)*.44}
  if(mode===3&&opened){let rr=Math.hypot(x,y);if(rr<1.55){let a=angle*2.2+rr*1.1,xx=x*C(a)-y*S(a);y=x*S(a)+y*C(a);x=xx;z-=.6*(1-rr/1.55)}}
  if(mode===4){let xx=x*ca-z*sa;z=x*sa+z*ca;x=xx}
  let q=project(x,y,z),px=q[0],py=q[1];if(touch){let dx=px-touch.x,dy=py-touch.y,ds=Math.hypot(dx,dy)||1,f=Math.exp(-ds*ds/(mode===2?12500:8000));let dir=mode===4?-1:1;d.vx=mix(d.vx,dir*dx/ds*f*(42+strength*25),.15);d.vy=mix(d.vy,dir*dy/ds*f*(42+strength*25),.15)}else{d.vx*=.91;d.vy*=.91}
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
function end(e){if(!pointers.has(e.pointerId))return;pointers.delete(e.pointerId);if(pointers.size)return;pointer=null;if(!pinched&&e.type!=='pointercancel'){if(!moved){if(mode===0)cast(3,e.clientX,e.clientY);if(mode===1)turnPage(e.clientX<W/2?-1:1);if(mode===2)awaken();if(mode===3)openPortal();if(mode===4){let best=null,min=75;for(let n of nodes){if(!n.p||typeof n.p==='number')continue;let d=Math.hypot(n.p[0]-e.clientX,n.p[1]-e.clientY);if(d<min){min=d;best=n}}if(best&&!linked.includes(best)){linked.push(best);burst(best.p[0],best.p[1],palettes[4][2],.35);message(linked.length+' stars linked')}else burst(e.clientX,e.clientY,palettes[4][0],.3)}}}startPoint=null;pinched=false}
trace.addEventListener('pointerup',end);trace.addEventListener('pointercancel',end);trace.addEventListener('wheel',e=>{e.preventDefault();zoomTo=clamp(zoomTo*Math.exp(-e.deltaY*.001),.6,2.1)},{passive:false});
function chime(f){if(muted)return;try{audioCtx??=new (window.AudioContext||window.webkitAudioContext)();if(audioCtx.state==='suspended')audioCtx.resume();let at=audioCtx.currentTime,n=audioCtx.createBuffer(1,Math.floor(audioCtx.sampleRate*.42),audioCtx.sampleRate),b=n.getChannelData(0);for(let j=0;j<b.length;j++){let t=j/b.length;b[j]=(R()*2-1)*Math.sin(t*PI)*Math.pow(1-t,2)}let src=audioCtx.createBufferSource(),filter=audioCtx.createBiquadFilter(),gain=audioCtx.createGain();src.buffer=n;filter.type='bandpass';filter.frequency.setValueAtTime(f*2,at);filter.frequency.exponentialRampToValueAtTime(f*4,at+.4);gain.gain.value=.22;src.connect(filter);filter.connect(gain);gain.connect(audioCtx.destination);src.start()}catch(_){}}
function toggleSound(){muted=!muted;$('sound').classList.toggle('active',!muted);$('sound').setAttribute('aria-label',muted?'Enable sound':'Mute sound');$('soundGlyph').textContent=muted?'♫':'♪';$('soundMenu').textContent=muted?'Enable sound':'Mute sound';if(!muted)chime(440);message(muted?'Sound off':'Sound on')}
function menu(show){$('menuPanel').hidden=!show;$('menu').setAttribute('aria-expanded',String(show))}
function nativeFS(){return document.fullscreenElement||document.webkitFullscreenElement}
function setImmersion(yes){immersion=yes;app.classList.toggle('immersive',yes);$('fullMenu').textContent=yes?'Exit fullscreen':'Enter fullscreen';menu(false);resize()}
function fullscreen(){if(immersion){let f=document.exitFullscreen||document.webkitExitFullscreen;if(nativeFS()&&f)try{Promise.resolve(f.call(document)).catch(()=>{})}catch(_){}setImmersion(false);return}setImmersion(true);let f=app.requestFullscreen||app.webkitRequestFullscreen;if(f)try{Promise.resolve(f.call(app)).catch(()=>message('Immersive view · native fullscreen unavailable'))}catch(_){message('Immersive view · native fullscreen unavailable')}}
modes.forEach((m,i)=>{for(let [id,full] of [['modebar',false],['menuModes',true]]){let b=document.createElement('button');b.dataset.mode=i;b.setAttribute('aria-pressed','false');let s=document.createElement('span');s.className='glyph';s.textContent=m.glyph;b.append(s,document.createTextNode(full?' '+m.name:m.short));b.onclick=()=>{switchMode(i);menu(false)};$(id).appendChild(b)}});
$('menu').onclick=()=>menu($('menuPanel').hidden);$('closeMenu').onclick=()=>menu(false);$('home').onclick=e=>{e.preventDefault();switchMode(0)};$('sound').onclick=toggleSound;$('soundMenu').onclick=toggleSound;$('fullscreen').onclick=fullscreen;$('fullMenu').onclick=fullscreen;$('reset').onclick=()=>{switchMode(mode,true);message('Realm restored');menu(false)};
document.querySelectorAll('[data-quality]').forEach(b=>b.onclick=()=>{quality=b.dataset.quality;document.querySelectorAll('[data-quality]').forEach(q=>q.classList.toggle('selected',q===b));populate();resize();message(quality+' quality')});
$('radiance').addEventListener('input',e=>{radiance=Number(e.target.value)/100;$('radianceValue').textContent=e.target.value+'%';app.style.setProperty('--radiance',radiance)});
$('rotate').onclick=()=>{auto=!auto;$('rotate').textContent=auto?'Pause ambient rotation':'Resume ambient rotation';renderContext()};
['fullscreenchange','webkitfullscreenchange'].forEach(event=>document.addEventListener(event,()=>{if(!nativeFS()&&immersion)setImmersion(false)}));window.addEventListener('resize',resize);window.addEventListener('blur',()=>{pointers.clear();pointer=null;startPoint=null});window.addEventListener('keydown',e=>{if(e.key==='Escape'){if(!$('menuPanel').hidden)menu(false);else if(immersion)fullscreen()}if(/^[1-5]$/.test(e.key))switchMode(+e.key-1)});
canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();fallback();populate();makeBackground();resize()});
populate();makeBackground();switchMode(0,true);for(const d of dots){d.x=d.tx;d.y=d.ty;d.z=d.tz;}morph=1;resize();requestAnimationFrame(animate);
})();
