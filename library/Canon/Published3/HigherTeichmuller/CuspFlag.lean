import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem

/-!
# The flag of a framed local system at a cusp of the universal cover

A framed local system on a surface with punctures gives an equivariant map from the Farey set, the
cusps of the universal cover, to the flag variety.  Its value at a cusp is the flag of the framing
near the puncture under the cusp, carried to the fibre at the base point along the cover.

## Main definitions

* `Published3.IsCuspFlag`: a flag is the value of this map at a cusp.
-/

namespace Published3

open Filter FockGoncharov Topology

/-- The flag `F` is the value `β(c)` at the cusp `c` of the equivariant map `β` from the Farey set
to the flags that a framed local system `L` on the punctured surface `M ∖ P` gives.  Here
`p : E → M ∖ P` is the universal cover, `e₀` its base point and `c` the filter of the neighbourhoods
of a cusp of `E`.  The cusp lies over a puncture `q`, and for all points `e` near the cusp the flag
of the framing near `q`, taken at `p e` and carried to the base point along the image of any path
from `e` to `e₀`, is `F`.

See more: fock-goncharov-moduli-local-systems p.10
Convention: the case G = PGL_m with punctures alone; the map is defined up to the group, and here it has values in the flags of the fibre at the base point, in the trivialisation of the local system. -/
def IsCuspFlag {K : Type*} [Field K] {m : ℕ} {M : Type*} [TopologicalSpace M] {P : Finset M}
    {E : Type*} [TopologicalSpace E] (L : FramedLocalSystem K m P) (p : C(E, ↥((P : Set M)ᶜ)))
    (e₀ : E) (c : Filter E) (F : Flag K m) : Prop :=
  ∃ q : P, Tendsto (fun e => (p e : M)) c (𝓝 (q : M)) ∧ ∀ᶠ e in c, ∀ γ : Path e e₀,
    transport L.localSystem (γ.map p.continuous) • L.flag q (p e) = F

end Published3
