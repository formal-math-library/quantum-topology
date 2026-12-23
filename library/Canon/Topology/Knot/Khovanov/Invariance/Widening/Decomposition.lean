import Canon.Topology.Knot.Khovanov.Invariance
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Limits Khovanov

namespace Khovanov.InvarianceWidening.Decomposition

/-- The skew square on `{0, 1}` over `ZMod 2` with every vertex `ZMod 2` and zero edges.
See more: Khovanov, A categorification of the Jones polynomial, §5.3, pdf p. 27.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
abbrev zeroSquareMod2 : SkewCube (Fin 2) (ModuleCat.{0} (ZMod 2)) where
  obj _ := ModuleCat.of (ZMod 2) (ZMod 2)
  map _ _ _ := 0
  anticomm _ _ _ _ _ _ _ := by simp

/-- The summand `10` in degree `2` of the square is `0`.
See more: Khovanov, A categorification of the Jones polynomial, §5.3, pdf p. 27.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem faceSummand_oneZero_two : zeroSquareMod2.faceSummand 0 1 true false 2 = ⊥ := by
  refine iSup_eq_bot.2 fun L => iSup_eq_bot.2 fun h => absurd h.2 ?_
  have key : ∀ L : Finset (Fin 2), L.card = 2 → (1 : Fin 2) ∈ L := by decide
  have hc : L.1.card = 2 := by exact_mod_cast L.2
  simp [key L.1 hc]

/-- The summand `01` in degree `1` (the vertex `{1}`) of the square over `ZMod 2` is nonzero: the
declaration, evaluated at an instance outside the print.
See more: Khovanov, A categorification of the Jones polynomial, §5.3, pdf p. 27.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem faceSummand_zeroOne_one_ne_bot : zeroSquareMod2.faceSummand 0 1 false true 1 ≠ ⊥ := by
  intro h
  have hmem : (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
      zeroSquareMod2.obj L.1) ⟨{1}, by simp⟩).hom (1 : ZMod 2) ∈
        zeroSquareMod2.faceSummand 0 1 false true 1 :=
    Submodule.mem_iSup_of_mem ⟨{1}, by simp⟩
      (Submodule.mem_iSup_of_mem (by decide) (LinearMap.mem_range_self _ _))
  rw [h, Submodule.mem_bot] at hmem
  have key : biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} =>
      zeroSquareMod2.obj L.1) ⟨{1}, by simp⟩ ≫ biproduct.π _ ⟨{1}, by simp⟩ = 𝟙 _ := by simp
  have := congrArg (fun g => g.hom (1 : ZMod 2)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    hmem, map_zero] at this
  exact absurd this (show (0 : ZMod 2) ≠ 1 by decide)

/-- Every edge of `zeroSquareMod2` is `0`, by its definition (`rfl`). That no cube `V_D1 ⊗ E_I''` of
a diagram has an edge `0` is not formalized here; the formalized
difference from the source's case is `two_eq_zero_ne_groundRing`.
See more: Khovanov, A categorification of the Jones polynomial, §3.2, pdf p. 10.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem zeroSquareMod2_map_eq_zero (L : Finset (Fin 2)) (c : Fin 2) (hc : c ∉ L) :
    zeroSquareMod2.map L c hc = 0 :=
  rfl

/-- The ring of `zeroSquareMod2` has `2 = 0`, while the print's ring
`R = ℤ[c]` has `2 ≠ 0`.
See more: Khovanov, A categorification of the Jones polynomial, §2.1, pdf p. 5.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem two_eq_zero_ne_groundRing : (2 : ZMod 2) = 0 ∧ (2 : GroundRing) ≠ 0 :=
  ⟨rfl, two_ne_zero⟩

end Khovanov.InvarianceWidening.Decomposition
