"""Regenerate the vector diagram with Python 3 and ReportLab 4."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path

c = Canvas(str(Path(__file__).with_name("selection.pdf")),
           pagesize=(480, 106), invariant=1)
c.setTitle("One proof after the masks have been selected")
c.setAuthor("Karan Javaji")
ink, teal, slate = (HexColor(k) for k in ["#142841","#00695F","#405873"])

def label(x, y, s, bold=False, color=ink, size=9):
    c.setFillColor(color)
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    c.drawCentredString(x,y,s)

def box(x,y,w,h,first,second,bold=False):
    c.setFillColor(HexColor("#E1F4EF" if bold else "#F0F4FA"))
    c.setStrokeColor(teal if bold else HexColor("#BBCADC"))
    c.roundRect(x,y,w,h,4,fill=1,stroke=1)
    label(x+w/2,y+h/2+1,first,True,teal if bold else ink)
    label(x+w/2,y+h/2-11,second,False,slate,8.8)

def edge(x,y,x2,y2):
    c.setStrokeColor(slate)
    c.setLineWidth(0.85)
    c.line(x,y,x2,y2)
    c.line(x2,y2,x2-4,y2+2)
    c.line(x2,y2,x2-4,y2-2)

box(1,32,86,42,"Masked input","difference D")
box(112,56,102,38,"Fix port to 0","evaluate D(0)")
box(112,12,102,38,"Fix port to 1","evaluate D(1)")
box(238,32,112,42,"Select one mask","take 0 if D(0) is nonzero")
box(375,32,104,42,"One child proof","all jet coordinates",True)
for y in (75,31):
    edge(87,53,111,y)
    edge(214,y,237,53)
edge(350,53,374,53)
label(294,83,"Repeat for each free port",False,slate,8.5)
label(427,21,"After the last port",False,teal,8.5)
c.showPage()
c.save()
