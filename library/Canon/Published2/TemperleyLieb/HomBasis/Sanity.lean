import Canon.Published2.TemperleyLieb.HomBasis
import Canon.TemperleyLieb.Algebra
import Canon.TemperleyLieb.Encircle
import Canon.TemperleyLieb.TensorIdeal
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Mathlib.Tactic

/-!
# Tests for diagrams as morphisms of the Temperley–Lieb category
-/

namespace Published2.TemperleyLieb.HomBasisSanity

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {l m n m' n' : ℕ}

/-! ### The morphism of a diagram -/

/-- The morphism of a diagram is the combination in which this diagram has coefficient one and every
other diagram has coefficient zero. -/
theorem homBasis_apply (d : Diagram m n) :
    homBasis k δ m n d = (Finsupp.single d 1 : Diagram m n →₀ k) :=
  rfl

/-- Vertical strands give the identity morphism. -/
theorem homBasis_id (n : ℕ) : homBasis k δ n n (Diagram.id n) = 𝟙 (TLCat.obj k δ n) :=
  rfl

/-- The composite of the morphisms of two diagrams is the morphism of the stacked diagram, times the
loop value for each closed loop. -/
theorem homBasis_comp (a : Diagram l m) (b : Diagram m n) :
    homBasis k δ l m a ≫ homBasis k δ m n b = δ ^ a.loops b • homBasis k δ l n (a.comp b) := by
  change compose δ (Finsupp.single a 1) (Finsupp.single b 1) =
    δ ^ a.loops b • (Finsupp.single (a.comp b) 1 : Diagram l n →₀ k)
  rw [compose_single_single, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul,
    mul_one]

/-- The endomorphisms of diagrams are the usual basis of the Temperley–Lieb algebra. -/
theorem homBasis_eq_basis (n : ℕ) (d : Diagram n n) : homBasis k δ n n d = TL.basis k δ n d :=
  rfl

/-- Diagrams side by side give the juxtaposed morphism. -/
theorem tensorHom_homBasis (a : Diagram m n) (b : Diagram m' n') :
    tensorHom (homBasis k δ m n a) (homBasis k δ m' n' b) =
      homBasis k δ (m + m') (n + n') (a.tensor b) := by
  change tensorLin (Finsupp.single a 1) (Finsupp.single b 1) = Finsupp.single (a.tensor b) 1
  rw [tensorLin_single_single, mul_one]

/-- The arc with both ends on the top edge, followed by the arc with both ends on the bottom edge,
is a loop. -/
theorem arcUp_comp_arcDown :
    homBasis k δ 0 2 Diagram.arcUp ≫ homBasis k δ 2 0 Diagram.arcDown =
      δ • 𝟙 (TLCat.obj k δ 0) := by
  rw [homBasis_comp, show Diagram.arcUp.loops Diagram.arcDown = 1 by decide, pow_one,
    show Diagram.arcUp.comp Diagram.arcDown = Diagram.id 0 by decide, homBasis_id]

/-! ### Integral morphisms -/

/-- A morphism is integral when all its coefficients lie in the subring. -/
theorem mem_integralHom_iff (R : Subring k) (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    x ∈ integralHom k δ R m n ↔ ∀ d, (homBasis k δ m n).repr x d ∈ R := by
  classical
  constructor
  · intro hx d
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      exacts [R.one_mem, R.zero_mem]
    | zero => rw [map_zero]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | smul r x _ hx =>
      change (homBasis k δ m n).repr ((r : k) • x) d ∈ R
      rw [map_smul]
      exact R.mul_mem r.2 hx
  · intro h
    rw [← (homBasis k δ m n).sum_repr x]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ (⟨_, h d⟩ : R)
      (Submodule.subset_span ⟨d, rfl⟩)

/-- If the loop value is in the subring, then the integral morphisms are the morphisms of the
Temperley–Lieb category over the subring. -/
theorem mem_integralHom_iff_exists (R : Subring k) (δ : R)
    (x : TLCat.obj k (δ : k) m ⟶ TLCat.obj k (δ : k) n) :
    x ∈ integralHom k (δ : k) R m n ↔
      ∃ y : TLCat.obj R δ m ⟶ TLCat.obj R δ n,
        ∀ d, (homBasis k (δ : k) m n).repr x d = (homBasis R δ m n).repr y d := by
  rw [mem_integralHom_iff]
  constructor
  · intro h
    refine ⟨∑ d, (⟨_, h d⟩ : R) • homBasis R δ m n d, fun d => ?_⟩
    rw [Module.Basis.repr_sum_self]
  · rintro ⟨y, hy⟩ d
    rw [hy]
    exact ((homBasis R δ m n).repr y d).2

/-- If the loop value is in the subring, then the composite of integral morphisms is integral. -/
theorem comp_mem_integralHom (R : Subring k) (hδ : δ ∈ R) {x : TLCat.obj k δ l ⟶ TLCat.obj k δ m}
    {y : TLCat.obj k δ m ⟶ TLCat.obj k δ n} (hx : x ∈ integralHom k δ R l m)
    (hy : y ∈ integralHom k δ R m n) : x ≫ y ∈ integralHom k δ R l n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [homBasis_comp]
      exact Submodule.smul_mem _ (⟨_, R.pow_mem hδ _⟩ : R) (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [Limits.comp_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      change _ ≫ ((r : k) • y) ∈ _
      rw [Linear.comp_smul]
      exact Submodule.smul_mem _ r hy
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    change ((r : k) • x) ≫ y ∈ _
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ r hx

/-- Over the rational numbers, three times the identity is an integral morphism with respect to the
integers, and half the identity is not. -/
theorem smul_id_mem_integralHom (δ : ℚ) (n : ℕ) :
    (3 : ℚ) • 𝟙 (TLCat.obj ℚ δ n) ∈ integralHom ℚ δ (Int.castRingHom ℚ).range n n ∧
      (1 / 2 : ℚ) • 𝟙 (TLCat.obj ℚ δ n) ∉ integralHom ℚ δ (Int.castRingHom ℚ).range n n := by
  constructor
  · exact Submodule.smul_mem _ (⟨3, 3, by norm_num⟩ : (Int.castRingHom ℚ).range)
      (Submodule.subset_span ⟨Diagram.id n, rfl⟩)
  · rw [mem_integralHom_iff]
    intro h
    obtain ⟨z, hz⟩ := h (Diagram.id n)
    rw [← homBasis_id, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, eq_intCast] at hz
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℚ) = 1 := by rw [hz]; norm_num
      exact_mod_cast this
    omega

/-- If the loop value is not in the subring, then composites of integral morphisms need not be
integral: a loop with value one half. -/
theorem arcUp_comp_arcDown_notMem :
    homBasis ℚ (1 / 2) 0 2 Diagram.arcUp ≫ homBasis ℚ (1 / 2) 2 0 Diagram.arcDown ∉
      integralHom ℚ (1 / 2) (Int.castRingHom ℚ).range 0 0 := by
  rw [arcUp_comp_arcDown]
  exact (smul_id_mem_integralHom _ 0).2

end Published2.TemperleyLieb.HomBasisSanity
