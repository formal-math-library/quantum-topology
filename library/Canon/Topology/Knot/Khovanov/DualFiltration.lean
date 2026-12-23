/-
The dual filtration of a filtered complex.
-/
import Canon.Topology.Knot.Khovanov.LeeSpectralSequence

/-!
# The dual filtration

A finite decreasing filtration `C = C_0 ⊃ C_1 ⊃ ⋯ ⊃ C_n = 0` of a complex by subcomplexes gives
a filtration of the dual complex by annihilators, `C*_{-i} = {x ∈ C* | ⟨x, y⟩ = 0 for y ∈ C_i}`,
which runs from `C*_0 = 0` up to `C*_{-n} = C*`.  `CochainComplex.FiniteFiltration.dualFiltration`
is this filtration, with the index of the source: level `0` is the annihilator of `C_0`, so
that it is zero when `C_0 = C`, and the levels grow as the index goes down.  The dual complex
is `CochainComplex.linearDual` of `Canon.Topology.Knot.Khovanov.LeeSpectralSequence`.
-/

open CategoryTheory

namespace CochainComplex

/-- The dual filtration of a finite decreasing filtration `F` of a complex `K` of `R`-modules: the
filtration of the dual complex `K.linearDual` whose level `j` is the annihilator of the level `-j`
of `F`.  In the source's notation `C*_{-i} = {x ∈ C* | ⟨x, y⟩ = 0 for all y ∈ C_i}`; when
`C_0 = C` and `C_n = 0` it runs `0 = C*_0 ⊂ C*_{-1} ⊂ ⋯ ⊂ C*_{-n} = C*`.

See more: rasmussen-slice-genus p.8; rasmussen-slice-genus p.8 -/
def FiniteFiltration.dualFiltration {R : Type*} [CommRing R]
    {K : CochainComplex (ModuleCat R) ℤ} (F : K.FiniteFiltration) :
    K.linearDual.FiniteFiltration where
  F j n := (F.F (-j) (-n)).dualAnnihilator
  antitone n _ _ hij := Submodule.dualAnnihilator_anti (F.antitone (-n) (neg_le_neg hij))
  d_mem _ _ _ φ hφ := (Submodule.mem_dualAnnihilator _).2 fun y hy =>
    (Submodule.mem_dualAnnihilator φ).1 hφ _ (F.d_mem _ _ _ y hy)
  exists_eq_top := by
    obtain ⟨b, hb⟩ := F.exists_eq_bot
    exact ⟨-b, fun n => by rw [neg_neg, hb, Submodule.dualAnnihilator_bot]; rfl⟩
  exists_eq_bot := by
    obtain ⟨a, ha⟩ := F.exists_eq_top
    exact ⟨-a, fun n => by rw [neg_neg, ha, Submodule.dualAnnihilator_top]; rfl⟩

end CochainComplex
