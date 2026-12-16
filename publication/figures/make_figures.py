"""Original explanatory figures for CP526; reads frozen S4 table without rerunning certificates.
Python 3, numpy, matplotlib; Chinese labels require Noto Sans CJK SC.
Usage from package root: python figures/make_figures.py
"""
from pathlib import Path
from fractions import Fraction
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Polygon, Rectangle
from matplotlib import font_manager as fm
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'figures'
navy, blue, teal, gold, gray = '#18394e','#3175a9','#168577','#d99927','#60676e'
plt.rcParams.update({'font.size':9, 'axes.spines.top':False,'axes.spines.right':False,
                     'pdf.fonttype':42,'ps.fonttype':42,'mathtext.fontset':'dejavusans',
                     'axes.labelcolor':navy,'text.color':navy,'axes.edgecolor':navy,
                     'xtick.color':navy,'ytick.color':navy,'savefig.facecolor':'white'})
# Explicitly choose a Chinese-capable font; use a named SC face when installed.
fontpaths = [p for p in fm.findSystemFonts() if 'NotoSansCJK-Regular' in p]
if not fontpaths:
    raise RuntimeError('Install Noto Sans CJK SC for Chinese figures.')
for lang in ('en','zh'):
    zh = lang == 'zh'
    # Type 3 outlines avoid CFF/TTC glyph-index mismatch in Chinese PDF viewers.
    plt.rcParams['pdf.fonttype'] = 3 if zh else 42
    plt.rcParams['font.family'] = ['sans-serif']
    plt.rcParams['font.sans-serif'] = ['Noto Sans CJK SC','Noto Sans CJK JP','DejaVu Sans'] if zh else ['DejaVu Sans']
    def T(en,cn): return cn if zh else en
    def save(fig, name):
        fig.savefig(OUT / f'{name}-{lang}.pdf', metadata={'Creator':'PathUAM figure script','Title':name,'Author':''})
        plt.close(fig)
    # Figure 1: exact P3 illustrative distribution; no grid claim.
    fig = plt.figure(figsize=(7.1,2.53))
    gs = fig.add_gridspec(2, 8, left=.07, right=.97, top=.97, bottom=.15,
                         height_ratios=[.42,1], hspace=.4, wspace=.55)
    ax = fig.add_subplot(gs[0,:]); ax.set_xlim(0,1); ax.set_ylim(0,1); ax.axis('off')
    fig.text(.012,.955,'(a)',weight='bold',va='top')
    ax.text(.13,.91,T('Prepare any site $x$','任取初始格点 $x$'),va='top',ha='center')
    pos=np.linspace(.055,.165,3)
    ax.plot(pos,[.34]*3,color=navy,lw=2)
    ax.scatter(pos,[.34]*3,s=65,c=[blue,'white','white'],edgecolor=navy,zorder=3)
    ax.annotate('',xy=(.29,.48),xytext=(.205,.48),arrowprops=dict(arrowstyle='->',color=navy,lw=1.5))
    ax.text(.43,.74,T('Draw $t\\sim\\mu$ independently of $x$','独立于 $x$ 抽取 $t\\sim\\mu$'),ha='center',va='center')
    ax.text(.43,.26,r'$e^{itA}$',ha='center',va='center',fontsize=13)
    ax.annotate('',xy=(.67,.48),xytext=(.57,.48),arrowprops=dict(arrowstyle='->',color=navy,lw=1.5))
    ax.text(.825,.72,T('Measure site $y$','测量格点 $y$'),ha='center',va='center')
    ax.text(.825,.23,r'$M_{yx}(t)=|[e^{itA}]_{yx}|^2$',ha='center',va='center')
    c=1/np.sqrt(3); a=(1+c)**2/4; b=(1-c)**2/4; u=1/3
    M1=np.array([[a,u,b],[u,u,u],[b,u,a]])
    M2=np.array([[b,u,a],[u,u,u],[a,u,b]])
    U=(M1+M2)/2
    assert np.allclose(U,np.ones((3,3))/3)
    axes=[fig.add_subplot(gs[1,0:2]),fig.add_subplot(gs[1,3:5]),fig.add_subplot(gs[1,6:8])]
    for i,(h,mat,title) in enumerate(zip(axes,[M1,M2,U],[r'$M(t_1)$',r'$M(t_2)$',r'$J_3/3$'])):
        h.imshow(mat,vmin=0,vmax=2/3,cmap='Blues',interpolation='nearest')
        for j in range(3):
            for k in range(3):
                v=mat[j,k]; label=r'$1/3$' if abs(v-u)<1e-8 else ('$a$' if abs(v-a)<1e-8 else '$b$')
                h.text(k,j,label,ha='center',va='center',color='white' if v>.5 else navy,fontsize=10)
        h.set_xticks(range(3),['1','2','3']);h.set_yticks(range(3),['1','2','3'])
        h.tick_params(length=0,pad=2);h.set_title(title,fontsize=10,pad=4)
        for sp in h.spines.values(): sp.set_visible(False)
        if i==0: h.set_ylabel(T('Output $y$','末态 $y$'),labelpad=3); h.set_xlabel(T('Input $x$','初态 $x$'),labelpad=3)
    fig.text(.012,.59,'(b)',weight='bold')
    fig.text(.365,.375,r'$+$',ha='center',va='center',fontsize=14)
    fig.text(.635,.375,r'$\longrightarrow$',ha='center',va='center',fontsize=16)
    fig.text(.635,.453,r'$\div 2$',ha='center',va='center',fontsize=9)
    fig.text(.50,.018,T('Equal weights $p_1=p_2=1/2$','等权平均 $p_1=p_2=1/2$'),ha='center')
    save(fig,'fig1-protocol')
    # Figure 2: classify the exact periodic residue condition (not a finite numerical search).
    arr=np.zeros((10,21),dtype=int)
    for r in range(210):
        if r%6==0 or r%15==0 or r%21==0: val=0
        elif r%2==0: val=3
        elif r%3==0: val=2
        else: val=1
        arr.flat[r]=val
    fig, ax=plt.subplots(figsize=(7.1,2.65))
    fig.subplots_adjust(left=.105,right=.985,top=.94,bottom=.29)
    ax.imshow(arr,aspect='auto',cmap=ListedColormap([gray,blue,teal,gold]),vmin=-.5,vmax=3.5,interpolation='nearest')
    ax.set_xticks(range(21));ax.set_yticks(range(10),[str(21*i) for i in range(10)])
    ax.set_xticks(np.arange(-.5,21,1),minor=True);ax.set_yticks(np.arange(-.5,10,1),minor=True)
    ax.grid(which='minor',color='white',lw=.65); ax.tick_params(which='minor',length=0)
    ax.tick_params(which='major',length=0,labelsize=8)
    ax.set_xlabel(T('Column offset','列偏移'),labelpad=1)
    ax.set_ylabel(T('Row base','行基数'),labelpad=2)
    for row,col in zip(*np.where(arr==0)):
        ax.text(col,row,'×',ha='center',va='center',color='white',fontsize=8)
    ax.add_patch(Rectangle((5.54,-.46),.92,.92,fill=False,ec='#f2cb58',lw=1.7))
    for v,x,label in [(1,.11,T('Odd, $3\\nmid q$','奇数，$3\\nmid q$')),(2,.34,T('Odd, $3\\mid q$','奇数，$3\\mid q$')),(3,.56,T('Even, $3\\nmid q$','偶数，$3\\nmid q$')),(0,.79,T('Forbidden','不允许'))]:
        fig.add_artist(Rectangle((x,.105),.023,.043,transform=fig.transFigure,fc=[gray,blue,teal,gold][v],ec='none'))
        fig.text(x+.029,.126,label,va='center',fontsize=8)
    fig.text(.105,.025,T('Residue = row base + column offset. Exceptional admitted modulus: $q=6$.','剩余类 = 行基数 + 列偏移；例外允许模数为 $q=6$。'),fontsize=8)
    save(fig,'fig2-classification')
    # Figure 3a: exact signed-gap rational readouts from the second S4.6 table.
    s=(ROOT/'supplement.md').read_text()
    section=s.split('| q | n (b=0,1) | Nonzero relations (b=0,1) |')[1].split('All thirteen physical')[0]
    vals=[]
    for line in section.splitlines():
        match=re.match(r'\|\s*(\d+)\s*\|[^|]+\|[^|]+\|\s*(\d+/\d+)\s*\|\s*(\d+/\d+)\s*\|',line)
        if match:
            vals.append((int(match[1]),Fraction(match[2]),Fraction(match[3])))
    assert len(vals)==13 and all(a>0 and b>0 for _,a,b in vals)
    q=np.array([i[0] for i in vals]); data=np.array([[float(v[1])/1e6,float(v[2])/1e6] for v in vals])
    fig=plt.figure(figsize=(7.1,2.65)); gs=fig.add_gridspec(1,2,width_ratios=[1.45,1],left=.092,right=.985,top=.86,bottom=.21,wspace=.27)
    ax=fig.add_subplot(gs[0]); ax.axhline(0,color=gray,lw=.8)
    ax.grid(axis='y',color='#e4e8ea',lw=.6)
    ax.scatter(q,data[:,0],s=27,marker='o',c=blue,label='$b=0$',zorder=3)
    ax.scatter(q,data[:,1],s=30,marker='^',c=teal,label='$b=1$',zorder=3)
    ax.set_xlim(14,146); ax.set_ylim(0,33); ax.set_xticks([20,40,60,80,100,120,140])
    ax.set_xlabel(T('Modulus $q$','模数 $q$')); ax.set_ylabel(r'$L_{\mathrm{signed}}$ ($10^6$)')
    ax.legend(frameon=False,loc='upper right',ncol=2,fontsize=8,handletextpad=.2,columnspacing=.75)
    ax.set_title(T('(a) Finite-sector positivity','(a) 有限扇区正性'),loc='left',fontweight='bold',fontsize=9,pad=8)
    ax.text(.02,.04,T('Zero threshold','零阈值'),transform=ax.transAxes,fontsize=8,color=gray)
    # Figure 3b: illustrative two-dimensional convex geometry, not a computed grid.
    ax=fig.add_subplot(gs[1]); ax.set_title(T('(b) Actual-grid convexity','(b) 实际网格凸性'),loc='left',fontweight='bold',fontsize=9,pad=8)
    theta=np.linspace(0,2*np.pi,200); curve=np.c_[np.cos(theta),.72*np.sin(theta)]
    ax.fill(curve[:,0],curve[:,1],color='#eaf1f4');ax.plot(curve[:,0],curve[:,1],color=gray,lw=.9)
    th=np.arange(17)*2*np.pi/17+.1
    points=np.c_[np.cos(th),.72*np.sin(th)]
    ax.scatter(points[:,0],points[:,1],s=14,c=gray,zorder=3)
    sel=points[[1,7,12]]
    ax.add_patch(Polygon(sel,closed=True,facecolor='#b8dfd7',edgecolor=teal,lw=1.5,alpha=.8))
    ax.scatter(sel[:,0],sel[:,1],s=42,c=teal,edgecolor='white',lw=.7,zorder=5)
    target=sel.mean(axis=0); ax.scatter(*target,marker='*',s=115,color=gold,edgecolor=navy,lw=.6,zorder=6)
    ax.text(target[0]+.10,target[1]+.09,r'$y\in\operatorname{ri} C$',fontsize=9)
    ax.text(-.88,.44,'$C$',fontsize=10)
    ax.set_aspect('equal');ax.set_xlim(-1.1,1.1);ax.set_ylim(-.9,.9);ax.axis('off')
    fig.text(.57,.075,T('Schematic: dense grid image','示意：稠密网格像'),fontsize=8)
    fig.text(.57,.018,r'$L\leq\lfloor N^2/4\rfloor+1$',fontsize=10)
    save(fig,'fig3-proof')
