import Canon.Topology.CWComplex.Classical.NAd
import Mathlib.Topology.Homotopy.Equiv

universe u v

open Set Topology ContinuousMap

namespace Topology.NAd.Sanity

/-- The index of the single subspace `X₁` of a 2-ad. -/
def fin0 : Fin (2 - 1) := ⟨0, by decide⟩

/-- The two-point space with the indiscrete topology. -/
def IndiscreteBool : Type := Bool

/-- The indiscrete topology (`⊤`) on the two-point space. -/
instance : TopologicalSpace IndiscreteBool := ⊤

/-- The two-point space `IndiscreteBool` is indiscrete. -/
instance : IndiscreteTopology IndiscreteBool := ⟨rfl⟩

/-- The point as a CW complex (one 0-cell). -/
instance : CWSpace Unit := {}

/-- A 2-ad on `X` is exactly a closed subspace of `X`, i.e. a pair `(X, X₁)` with `X₁` closed. Catalogue: ht-def-n-ad. -/
theorem nonempty_equiv_nAd_two (X : Type u) [TopologicalSpace X] :
    Nonempty (NAd 2 X ≃ {s : Set X // IsClosed s}) :=
  ⟨{ toFun := fun A => ⟨A.sub fin0, A.isClosed_sub fin0⟩
     invFun := fun s => ⟨fun _ => s.1, fun _ => s.2⟩
     left_inv := fun A => by
       obtain ⟨s, hs⟩ := A
       dsimp only
       congr 1
       funext i
       exact congrArg s (Fin.ext (by have := i.2; show 0 = i.val; omega))
     right_inv := fun _ => rfl }⟩

/-- A 1-ad is just the space: there is exactly one 1-ad on `X` (no subspaces). Catalogue:
ht-def-n-ad. -/
theorem nAd_one_eq (X : Type u) [TopologicalSpace X] (A B : NAd 1 X) : A = B := by
  obtain ⟨s, hs⟩ := A
  obtain ⟨t, ht⟩ := B
  congr 1
  funext i
  exact Fin.elim0 i

/-- There is no 2-ad `(ℝ; (0, 1))`: the subspaces of an n-ad are closed. Catalogue: ht-def-n-ad. -/
theorem not_exists_nAd_sub_Ioo : ¬ ∃ A : NAd 2 ℝ, A.sub fin0 = Ioo 0 1 := by
  rintro ⟨A, hA⟩
  have h := A.isClosed_sub fin0
  rw [hA, isClosed_Ioo_iff] at h
  norm_num at h

/-- A homotopy equivalence of n-ads restricts to a homotopy equivalence `Xᵢ ≃ₕ Yᵢ` of each pair
of corresponding subspaces. Catalogue: ht-def-n-ad. -/
theorem nonempty_homotopyEquiv_sub {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {A : NAd n X} {B : NAd n Y} (e : A.HomotopyEquiv B) (i : Fin (n - 1)) :
    Nonempty (A.sub i ≃ₕ B.sub i) := by
  obtain ⟨F⟩ := e.left_inv
  obtain ⟨G⟩ := e.right_inv
  let f : C(A.sub i, B.sub i) :=
    ⟨fun x => ⟨e.toFun x, e.mapsTo_toFun i x.2⟩,
      (e.toFun.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(B.sub i, A.sub i) :=
    ⟨fun y => ⟨e.invFun y, e.mapsTo_invFun i y.2⟩,
      (e.invFun.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨{ toFun := f, invFun := g
           left_inv := ⟨{ toFun := fun p => ⟨F (p.1, p.2.1), F.prop p.1 i p.2.2⟩
                          continuous_toFun := (F.continuous.comp (continuous_fst.prodMk
                            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                          map_zero_left := fun x => Subtype.ext (F.apply_zero x.1)
                          map_one_left := fun x => Subtype.ext (F.apply_one x.1) }⟩
           right_inv := ⟨{ toFun := fun p => ⟨G (p.1, p.2.1), G.prop p.1 i p.2.2⟩
                           continuous_toFun := (G.continuous.comp (continuous_fst.prodMk
                             (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                           map_zero_left := fun y => Subtype.ext (G.apply_zero y.1)
                           map_one_left := fun y => Subtype.ext (G.apply_one y.1) }⟩ }⟩

/-- The 2-ads `(pt; ∅)` and `(pt; pt)` are not homotopy equivalent as 2-ads, although their
underlying spaces are equal: a map of 2-ads `(pt; pt) → (pt; ∅)` would send the point into `∅`.
Catalogue: ht-def-n-ad. -/
theorem not_nonempty_homotopyEquiv_empty_univ :
    ¬ Nonempty ((⟨fun _ => ∅, fun _ => isClosed_empty⟩ : NAd 2 Unit).HomotopyEquiv
      (⟨fun _ => univ, fun _ => isClosed_univ⟩ : NAd 2 Unit)) := by
  rintro ⟨e⟩
  simpa using e.mapsTo_invFun fin0 (mem_univ ())

/-- For 1-ads, a homotopy equivalence of n-ads is a homotopy equivalence of spaces. Catalogue:
ht-def-n-ad. -/
theorem nonempty_homotopyEquiv_iff_of_nAd_one {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (A : NAd 1 X) (B : NAd 1 Y) :
    Nonempty (A.HomotopyEquiv B) ↔ Nonempty (X ≃ₕ Y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F⟩ := e.left_inv
    obtain ⟨G⟩ := e.right_inv
    exact ⟨⟨e.toFun, e.invFun, ⟨F.toHomotopy⟩, ⟨G.toHomotopy⟩⟩⟩
  · rintro ⟨h⟩
    obtain ⟨F⟩ := h.left_inv
    obtain ⟨G⟩ := h.right_inv
    exact ⟨{ toFun := h.toFun, invFun := h.invFun
             mapsTo_toFun := fun i => Fin.elim0 i
             mapsTo_invFun := fun i => Fin.elim0 i
             left_inv := ⟨⟨F, fun _ i => Fin.elim0 i⟩⟩
             right_inv := ⟨⟨G, fun _ i => Fin.elim0 i⟩⟩ }⟩

/-- On a CW complex, the n-ads with all subspaces empty and with all subspaces the whole space are
CW n-ads (`∅` and `X` are subcomplexes). Catalogue: ht-def-n-ad. -/
theorem isCW_empty_and_univ (n : ℕ) (X : Type u) [TopologicalSpace X] [CWSpace X] :
    (⟨fun _ => ∅, fun _ => isClosed_empty⟩ : NAd n X).IsCW ∧
      (⟨fun _ => univ, fun _ => isClosed_univ⟩ : NAd n X).IsCW := by
  refine ⟨fun _ => ⟨⟨∅, fun _ => ∅, isClosed_empty, by simp⟩, rfl⟩,
    fun _ => ⟨⟨univ, fun _ => univ, isClosed_univ, ?_⟩, rfl⟩⟩
  rw [empty_union]
  simpa [iUnion_coe_set] using CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))

/-- Each subspace of a CW n-ad is a union of open cells of `X`. Catalogue: ht-def-n-ad. -/
theorem IsCW.exists_iUnion_openCell {n : ℕ} {X : Type u} [TopologicalSpace X] [CWSpace X]
    {A : NAd n X} (hA : A.IsCW) (i : Fin (n - 1)) :
    ∃ I : ∀ m, Set (RelCWComplex.cell (univ : Set X) m),
      ⋃ (m : ℕ) (j : I m), RelCWComplex.openCell (C := (univ : Set X)) m j = A.sub i := by
  obtain ⟨E, hE⟩ := hA i
  exact ⟨E.I, by rw [← hE]; exact CWComplex.Subcomplex.union⟩

/-- Every CW n-ad is m-cofibrant. Catalogue: ht-def-n-ad. -/
theorem isMCofibrant_of_isCW {n : ℕ} {X : Type u} [TopologicalSpace X] [CWSpace X] (A : NAd n X)
    (hA : A.IsCW) : A.IsMCofibrant :=
  ⟨X, inferInstance, inferInstance, A, hA,
    ⟨{ toFun := ContinuousMap.id X, invFun := ContinuousMap.id X
       mapsTo_toFun := fun _ _ hx => hx, mapsTo_invFun := fun _ _ hx => hx
       left_inv := HomotopicWith.refl _ fun _ _ hx => hx
       right_inv := HomotopicWith.refl _ fun _ _ hx => hx }⟩⟩

/-- The 2-ad (indiscrete two-point space; whole space) is m-cofibrant: it is homotopy equivalent
as a 2-ad to `(pt; pt)`, although the space is not Hausdorff and so carries no CW structure and
is homeomorphic to no CW complex. Catalogue: ht-def-n-ad. -/
theorem isMCofibrant_indiscreteBool :
    (⟨fun _ => univ, fun _ => isClosed_univ⟩ : NAd 2 IndiscreteBool).IsMCofibrant := by
  classical
  refine ⟨Unit, inferInstance, inferInstance, ⟨fun _ => univ, fun _ => isClosed_univ⟩,
    (isCW_empty_and_univ 2 Unit).2, ⟨?_⟩⟩
  exact
    { toFun := ContinuousMap.const _ ()
      invFun := ⟨fun _ => (show IndiscreteBool from true), continuous_of_discreteTopology⟩
      mapsTo_toFun := fun _ _ _ => mem_univ _
      mapsTo_invFun := fun _ _ _ => mem_univ _
      left_inv := ⟨{ toFun := fun p => if (p.1 : ℝ) = 0 then (show IndiscreteBool from true)
                                       else p.2
                     continuous_toFun := continuous_of_indiscreteTopology
                     map_zero_left := fun x => by simp; rfl
                     map_one_left := fun x => by simp
                     prop' := fun _ _ _ _ => mem_univ _ }⟩
      right_inv := HomotopicWith.refl _ fun _ _ _ => mem_univ _ }

/-- Each subspace of an m-cofibrant n-ad has the homotopy type of a CW complex, namely of a
subcomplex of a CW complex. Catalogue: ht-def-n-ad. -/
theorem IsMCofibrant.exists_homotopyEquiv_subcomplex {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : NAd n X} (hA : A.IsMCofibrant) (i : Fin (n - 1)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWSpace Y)
      (E : RelCWComplex.Subcomplex (univ : Set Y)), Nonempty (A.sub i ≃ₕ (E : Set Y)) := by
  obtain ⟨Y, _, _, B, hB, ⟨e⟩⟩ := hA
  obtain ⟨E, hE⟩ := hB i
  obtain ⟨h⟩ := nonempty_homotopyEquiv_sub e i
  refine ⟨Y, inferInstance, inferInstance, E, ⟨?_⟩⟩
  rw [hE]
  exact h

/-- The triad `(I; {0}, {1})`: the unit interval with its two endpoints as the two closed
subspaces (a CW 3-ad: `I` with one 1-cell and the 0-cells `0`, `1`).
Catalogue: ht-def-n-ad. -/
def triadUnitInterval : NAd 3 unitInterval where
  sub := ![{0}, {1}]
  isClosed_sub i := by fin_cases i <;> exact isClosed_singleton

/-- The map `ℝ → ℝ` collapsing `[-1, 1]` to `0`, `x ↦ x - max (-1) (min x 1)`, deformed
to the identity by `t ↦ x - (1 - t) * max (-1) (min x 1)`. -/
def collapseIcc : C(ℝ, ℝ) :=
  ⟨fun x => x - max (-1) (min x 1), by fun_prop⟩

/-- Collapsing the subinterval `[-1, 1]` to `0` is a homotopy equivalence of 2-ads
`(ℝ; [-1, 1]) → (ℝ; {0})`, with inverse the identity; both homotopies are
`(t, x) ↦ x - (1 - t) * max (-1) (min x 1)`, which fixes `0` and keeps `[-1, 1]` in itself at
every stage.
Catalogue: ht-def-n-ad. -/
def homotopyEquivCollapseIcc :
    (⟨fun _ => Icc (-1) 1, fun _ => isClosed_Icc⟩ : NAd 2 ℝ).HomotopyEquiv
      (⟨fun _ => {0}, fun _ => isClosed_singleton⟩ : NAd 2 ℝ) where
  toFun := collapseIcc
  invFun := ContinuousMap.id ℝ
  mapsTo_toFun _ x hx := by
    obtain ⟨h1, h2⟩ := hx
    simp [collapseIcc, min_eq_left h2, max_eq_right h1]
  mapsTo_invFun _ _ hx := by
    simp only [mem_singleton_iff] at hx
    simp [hx]
  left_inv := ⟨{ toFun := fun p => p.2 - (1 - (p.1 : ℝ)) * max (-1) (min p.2 1)
                 continuous_toFun := by fun_prop
                 map_zero_left := fun x => by simp [collapseIcc]
                 map_one_left := fun x => by simp
                 prop' := fun t _ x hx => by
                   obtain ⟨h1, h2⟩ := hx
                   have ht0 := t.2.1
                   have ht1 := t.2.2
                   simp only [ContinuousMap.coe_mk, min_eq_left h2, max_eq_right h1]
                   constructor <;> nlinarith }⟩
  right_inv := ⟨{ toFun := fun p => p.2 - (1 - (p.1 : ℝ)) * max (-1) (min p.2 1)
                  continuous_toFun := by fun_prop
                  map_zero_left := fun x => by simp [collapseIcc]
                  map_one_left := fun x => by simp
                  prop' := fun t _ x hx => by
                    simp only [mem_singleton_iff] at hx
                    simp [hx] }⟩

end Topology.NAd.Sanity
