"""Build the manuscript body with Typst and the running matter with ReportLab.
Run with uv run --with typst==0.15.2 --with reportlab==5.1.3 --with pypdf==7.4.1 python paper/make.py
"""
from io import BytesIO
from pathlib import Path
import typst
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root=Path(__file__).resolve().parents[1]
src=Path(__file__).parent/'article.typ'
dest=root/'output/pdf/vote-splitting.pdf'
dest.parent.mkdir(exist_ok=True,parents=True)
raw=PdfReader(BytesIO(typst.compile(str(src))))
out=PdfWriter()
out.add_metadata({'/Author':'David Díaz Merino','/Title':'Shapley-Shubik power under false-name splitting with at most five nonunit identities','/Subject':'Game theory and combinatorics'})
for i,page in enumerate(raw.pages,1):
    w,h=float(page.mediabox.width),float(page.mediabox.height)
    buf=BytesIO()
    canvas=Canvas(buf,pagesize=(w,h),invariant=True)
    canvas.setStrokeColor(HexColor('#a1bcb7'))
    canvas.setFillColor(HexColor('#14645a'))
    canvas.setLineWidth(0.55)
    canvas.setFont('Helvetica-Bold',8.4)
    canvas.drawString(57,h-35,'GAME THEORY    /    WEIGHTED VOTING')
    canvas.drawRightString(w-57,h-35,'DAVID DÍAZ MERINO')
    canvas.line(57,h-43,w-57,h-43)
    canvas.line(57,44,w-57,44)
    canvas.setFont('Helvetica',8.5)
    canvas.drawString(57,30,'18 December 2026     /     Research note     /     CC BY 4.0')
    canvas.drawRightString(w-57,30,f'{i}    /    {len(raw.pages)}')
    canvas.save()
    page=out.add_page(page)
    page.merge_page(PdfReader(BytesIO(buf.getvalue())).pages[0])
out.write(dest)
print(dest,len(out.pages))
