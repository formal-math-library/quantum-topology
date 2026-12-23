/-
Tests for Gaussian elimination of complexes.
-/
import Canon.Published.Homology.GaussianElimination
import Canon.Published.Homology.GaussianElimination.Witnesses.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Double

namespace Published.Homology.GaussianElimination

open CategoryTheory Limits

universe v u w

section General

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex V c} (S : GaussianElimination K)

/-- The zigzag term is `μ u` for the morphism `u : rest i ⟶ source i` with `φ u = λ`. -/
theorem comp_mu_eq_zigzag {i j : ι} (h : c.Rel i j) (u : S.rest i ⟶ S.source i)
    (hu : u ≫ S.phi i j = S.lam i j) : u ≫ S.mu i j = S.zigzag i j := by
  have h1 := S.phi_phiInv i
  rw [c.next_eq' h] at h1
  rw [zigzag, ← hu, Category.assoc, reassoc_of% h1]

/-- The reduced differential is what the differential does on the copy of `rest i` in `K.X i` that
it does not send to `target j`: a morphism `f` from `rest i` with the components `0` at `target i`
and the identity at `rest i`, such that `d f` has the component `0` at `target j`. -/
theorem eq_reducedDifferential {i j : ι} (h : c.Rel i j) (f : S.rest i ⟶ K.X i)
    (hf : f ≫ (S.split i).hom ≫ biprod.snd = biprod.inr)
    (hd : f ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.fst = 0) :
    f ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.snd = S.reducedDifferential i j := by
  obtain ⟨u, hu⟩ : ∃ u : S.rest i ⟶ S.source i, f = S.inclRest i + u ≫ S.inclSource i := by
    refine ⟨f ≫ S.projSource i, ?_⟩
    have h1 := f ≫= S.total i
    have h2 : f ≫ S.projTarget i = 0 := by
      simpa [projTarget] using hf =≫ biprod.fst
    have h3 : f ≫ S.projRest i = 𝟙 _ := by
      simpa [projRest] using hf =≫ biprod.snd
    simp only [Preadditive.comp_add, reassoc_of% h2, reassoc_of% h3, zero_comp,
      Category.comp_id] at h1
    rw [Category.assoc]
    exact h1.symm.trans (by abel)
  have h2 : (-u) ≫ S.phi i j = S.lam i j := by
    simp only [hu, Preadditive.add_comp, Category.assoc] at hd
    rw [Preadditive.neg_comp, S.phi_eq, S.lam_eq]
    exact (eq_neg_of_add_eq_zero_left hd).symm
  have h3 := S.comp_mu_eq_zigzag h (-u) h2
  rw [reducedDifferential, ← h3, S.nu_eq, S.mu_eq, hu]
  simp [projRest]

/-- A complex with zero differential has nothing to cancel. -/
theorem isZero_source_of_d_eq_zero (h : ∀ i j, K.d i j = 0) (i : ι) : IsZero (S.source i) := by
  rw [IsZero.iff_id_eq_zero, ← S.phi_phiInv i]
  simp [phi, h]

end General

section Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V] [HasZeroObject V]

/-- The cancellation of one isomorphism `φ : B ≅ D` from a cochain complex, in which the matrix
`(φ, λ; μ, ν)` is the differential from `B ⊞ C` to `D ⊞ E`.  What remains has the objects `C` and
`E` there, the differential `ν - μ φ⁻¹ λ` between them, and the old components before and after. -/
theorem exists_cancel_one (K : CochainComplex V ℤ) (n : ℤ) {B C D E : V} (e : K.X n ≅ B ⊞ C)
    (e' : K.X (n + 1) ≅ D ⊞ E) (φ : B ≅ D) (l : C ⟶ D) (m : B ⟶ E) (ν : C ⟶ E)
    (h : e.inv ≫ K.d n (n + 1) ≫ e'.hom =
      biprod.desc (biprod.lift φ.hom m) (biprod.lift l ν)) :
    ∃ (S : GaussianElimination K) (a : S.rest n ≅ C)
      (b : S.rest (n + 1) ≅ E)
      (z : ∀ i, i ≠ n → i ≠ n + 1 → (S.rest i ≅ K.X i)),
      S.reducedDifferential n (n + 1) = a.hom ≫ (ν - l ≫ φ.inv ≫ m) ≫ b.inv ∧
      (∀ i h h', S.reducedDifferential i n = (z i h h').hom ≫ K.d i n ≫ e.hom ≫ biprod.snd ≫ a.inv) ∧
      (∀ i h h', S.reducedDifferential (n + 1) i =
        b.hom ≫ biprod.inr ≫ e'.inv ≫ K.d (n + 1) i ≫ (z i h h').inv) ∧
      ∀ i j h h' k k', S.reducedDifferential i j = (z i h h').hom ≫ K.d i j ≫ (z j k k').inv := by
  have d1 : biprod.inl ≫ e.inv ≫ K.d n (n + 1) ≫ e'.hom ≫ biprod.fst = φ.hom := by
    rw [reassoc_of% h]
    simp
  have d2 : biprod.inr ≫ e.inv ≫ K.d n (n + 1) ≫ e'.hom ≫ biprod.fst = l := by
    rw [reassoc_of% h]
    simp
  have d3 : biprod.inl ≫ e.inv ≫ K.d n (n + 1) ≫ e'.hom ≫ biprod.snd = m := by
    rw [reassoc_of% h]
    simp
  have d4 : biprod.inr ≫ e.inv ≫ K.d n (n + 1) ≫ e'.hom ≫ biprod.snd = ν := by
    rw [reassoc_of% h]
    simp
  obtain ⟨S, s, a, t, b, z, h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_summands K n e e' (by rw [d1]; infer_instance)
  refine ⟨S, a, b, z, ?_, fun i h h' => ?_, fun i h h' => ?_, fun i j h h' k k' => ?_⟩
  · have h8 := S.reducedDifferential_eq rfl s a t b (φ := φ.hom) (l := l) (m := m) (n := ν)
      (by simp [S.phi_eq, h1, h4, reassoc_of% d1]) (by simp [S.lam_eq, h2, h4, reassoc_of% d2])
      (by simp [S.mu_eq, h1, h6, reassoc_of% d3]) (by simp [S.nu_eq, h2, h6, reassoc_of% d4])
    rw [IsIso.Iso.inv_hom] at h8
    exact h8
  · have h8 : S.reducedDifferential i n =
        (z i h h').hom ≫ K.d i n ≫ e.hom ≫ biprod.snd ≫ a.inv := by
      rw [S.reducedDifferential_of_isZero (h0 i h), (h7 i h h').1, h3]
    exact h8
  · have h8 : S.reducedDifferential (n + 1) i =
        b.hom ≫ biprod.inr ≫ e'.inv ≫ K.d (n + 1) i ≫ (z i h h').inv := by
      simp [S.reducedDifferential_of_isZero (h0 (n + 1) (by simp)), (h7 i h h').2, h5]
    exact h8
  · have h8 : S.reducedDifferential i j = (z i h h').hom ≫ K.d i j ≫ (z j k k').inv := by
      rw [S.reducedDifferential_of_isZero (h0 i h), (h7 i h h').1, (h7 j k k').2]
    exact h8

/-- The complex `Z ⊞ Z ⟶ Z ⊞ Z` with the integer matrix `(1, 2; 3, 4)`, after the cancellation of
the entry `1`, becomes `Z ⟶ Z` with the differential `4 - 3 * 2 = -2`. -/
theorem exists_cancel_two_by_two (Z : V) :
    ∃ (S : GaussianElimination (HomologicalComplex.double
        (biprod.desc (biprod.lift (𝟙 Z) ((3 : ℤ) • 𝟙 Z))
          (biprod.lift ((2 : ℤ) • 𝟙 Z) ((4 : ℤ) • 𝟙 Z)))
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl)))
      (a : S.rest 0 ≅ Z) (b : S.rest 1 ≅ Z),
      S.reducedDifferential 0 1 = a.hom ≫ ((-2 : ℤ) • 𝟙 Z) ≫ b.inv := by
  have h : ∀ (f : Z ⊞ Z ⟶ Z ⊞ Z) (r : (ComplexShape.up ℤ).Rel 0 1),
      (HomologicalComplex.doubleXIso₀ f r).inv ≫ (HomologicalComplex.double f r).d 0 1 ≫
        (HomologicalComplex.doubleXIso₁ f r (by simp)).hom = f := by
    intro f r
    rw [HomologicalComplex.double_d f r (by simp)]
    simp
  obtain ⟨S, a, b, -, h', -⟩ := exists_cancel_one _ 0 (HomologicalComplex.doubleXIso₀ _ rfl)
    (HomologicalComplex.doubleXIso₁ _ rfl (by simp)) (Iso.refl Z) ((2 : ℤ) • 𝟙 Z)
    ((3 : ℤ) • 𝟙 Z) ((4 : ℤ) • 𝟙 Z) (h _ rfl)
  refine ⟨S, a, b, h'.trans ?_⟩
  congr 2
  simp only [Iso.refl_inv, Category.id_comp]
  rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, ← sub_smul]
  norm_num

end Cochain

/-- From the complex `ℤ ⟶ ℤ` with the differential `2` nothing can be cancelled. -/
theorem isZero_source_of_two (S : GaussianElimination (HomologicalComplex.double
      ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) (i : ℤ) :
    IsZero (S.source i) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 := S.phi_phiInv i
  by_cases hi : i = 0
  · subst hi
    have h2 : (ComplexShape.up ℤ).next 0 = 1 := by simp
    rw [h2, S.phi_eq, HomologicalComplex.double_d _ _ (by simp)] at h1
    have hmul : ∀ f g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ,
        (f ≫ g).hom (1 : ℤ) = (f.hom (1 : ℤ) * g.hom (1 : ℤ) : ℤ) := fun f g => by
      have h3 := g.hom.map_smul (f.hom (1 : ℤ) : ℤ) (1 : ℤ)
      simpa using h3
    set u := S.inclSource 0 ≫ (HomologicalComplex.doubleXIso₀ _ _).hom with hu
    set v := (HomologicalComplex.doubleXIso₀ _ _).inv ≫ S.projSource 0 with hv
    have huv : u ≫ v = 𝟙 _ := by simp [hu, hv]
    set w := (HomologicalComplex.doubleXIso₁ ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by simp)).inv ≫ S.projTarget 1 ≫
        S.phiInv 0 1 with hw
    have h4 : u ≫ ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ w = 𝟙 _ := by
      rw [← h1]
      simp [hu, hw]
    have h5 : v ≫ u = (2 : ℤ) • (v ≫ u ≫ w ≫ u) := by
      have h6 := v ≫= h4 =≫ u
      simpa using h6.symm
    have h7 : (v ≫ u) ≫ v ≫ u = v ≫ u := by simp [reassoc_of% huv]
    have h8 := hmul (v ≫ u) (v ≫ u)
    rw [h7] at h8
    have h9 : ((v ≫ u).hom (1 : ℤ) : ℤ) = 2 * (v ≫ u ≫ w ≫ u).hom (1 : ℤ) := by
      rw [h5]
      simp
    have h10 : ∀ x y : ℤ, x = x * x → x = 2 * y → x = 0 := by
      intro x y hx hy
      have h : x = 0 ∨ x - 1 = 0 := mul_eq_zero.1 (by
        rw [mul_sub, mul_one, ← hx, sub_self])
      clear hx
      lia
    have h12 : v ≫ u = 0 := by
      ext
      exact h10 _ _ h8 h9
    calc 𝟙 _ = u ≫ (v ≫ u) ≫ v := by simp [huv]
      _ = 0 := by simp [h12]
  · rw [← h1, S.phi_eq, HomologicalComplex.double_d_eq_zero₀ _ _ _ _ hi]
    simp

end Published.Homology.GaussianElimination
