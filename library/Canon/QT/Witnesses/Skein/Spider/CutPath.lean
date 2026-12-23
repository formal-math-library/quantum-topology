import Canon.Skein.Spider.CutPath
import Canon.Skein.Spider.CutPath.Sanity

namespace QT.Witnesses.Skein.Spider.CutPath

open Spider.CutPathSanity LinearSpiderData

noncomputable example : CutPath hFree ιH (sg [1, 1]) (sg [-1, -1]) hWeb := hCut

noncomputable example : StripCutPath b2Free ιB2 (Kuperberg.b2CutTile b2Free b2X)
    (.ofList [1, 2, 1, 1]) (.ofList [1, 1, 2, 1]) b2Web := b2Cut

noncomputable example : BoundaryArc a2Free ιA2 (.of 1) (.of 1) (.ofList [1, 1]) combWeb := iArc

end QT.Witnesses.Skein.Spider.CutPath
