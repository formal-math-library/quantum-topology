import Canon.Skein.Spider.Basic


universe u v w

namespace LinearSpiderData

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
variable (D : LinearSpiderData.{u, v, w} S R)

def IsPreSpider : Prop := D.toSpiderData.IsPreSpider

def IsSpider : Prop := D.toSpiderData.IsSpider

theorem isPreSpider_iff : D.IsPreSpider ↔ D.toSpiderData.IsPreSpider := Iff.rfl

theorem isSpider_iff : D.IsSpider ↔ D.toSpiderData.IsSpider := Iff.rfl

variable {D}

theorem IsSpider.toIsPreSpider (h : D.IsSpider) : D.IsPreSpider :=
  SpiderData.IsSpider.toIsPreSpider (D := D.toSpiderData) h

end LinearSpiderData
