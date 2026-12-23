import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Published2.BordismFamily.RegularCut
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The bottom stage of the index filtration

The last of the times in which a bordism runs is a function on it.  The index filtration of the
category of bordisms allows for this function the critical points of index at most `k`.  Its bottom
stage, for negative `k`, allows none.

## Main definitions

* `Published2.IndexFiltration.noncritical n d m K`: the tuples of disjoint bordisms whose last time
  has no critical points.
-/

open CategoryTheory HigherBord Published2.BordismFamily

namespace Published2.IndexFiltration

/-- The bottom stage of the **index filtration**: bordisms with a function without critical points.

Here the bordisms have dimension `n` and are embedded in `ℝ^∞ × ℝ^(d+1)`, and the function is the
last of the `d + 1` times.  The simplices of the level `K` of their `Γ`-object at `⟨m⟩` are the
`m`-tuples of disjoint families of such bordisms.  Those of the bottom stage are the tuples in which
the last time is a submersion on every bordism of every family, and so has no critical point.

See more: lurie-classification-tft-cobordism-hypothesis p.74
See more: lurie-classification-tft-cobordism-hypothesis p.73
Convention: bordisms are embedded, and the function is their last time, with values in an open interval in place of [0, 1]; bordisms with a structure belong to the stage when the bordisms under them do. -/
def noncritical (n d m : ℕ) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    (((PBordGamma n (d + 1)).obj m).obj K).Subcomplex where
  obj L := {p | ∀ β, ∃ (r : ℕ) (σ : PBordSimplex r n (d + 1) (fun i => (K.unop i).len) L.unop.len),
    σ.I = PBordGamma.intervals p ∧ Total.toInf '' σ.M = PBordGamma.total p β ∧
      IsRegularCut σ.M {Fin.last d} fun _ _ => Set.univ}
  map f p hp β := by
    obtain ⟨r, σ, hI, hM, hσ⟩ := hp β
    refine ⟨r, σ.spatial f.unop.toOrderHom, ?_, ?_, fun x hx _ t => ?_⟩
    · exact funext fun i => congrArg (IntSimplex.spatial _) (congrFun hI i)
    · exact (Total.toInf_image_preimage_map _ σ.M).trans (congrArg _ hM)
    · obtain ⟨v, hv, hvt⟩ := hσ (Total.map f.unop.toOrderHom x) hx (fun _ => trivial) t
      exact ⟨v, (σ.verticalSpace_spatial _ x hx).symm ▸ hv, hvt⟩

end Published2.IndexFiltration
