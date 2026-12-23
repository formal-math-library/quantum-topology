import Canon.Published2.TemperleyLieb.Reflection
import Canon.TemperleyLieb.Encircle
import Canon.TemperleyLieb.Presented.Sanity
import Canon.Skein.TemperleyLieb.Diagram
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.MarkovTrace

/-!
# Tests for the reflection of Temperley–Lieb diagrams

Values: a diagram goes to the diagram in which the points of the two edges are exchanged; a cup goes
to a cap; the generators and the unit are fixed; on three strands the product of the two generators
goes to the product in the other order, which is another element.
Properties: the reflection reverses composites and is an involution; on the algebra of `n` strands
it is the only antihomomorphism that fixes the generators, and on the presented algebra it is
`TemperleyLieb.dagger`; the Markov trace does not change.
-/

namespace Published2.TemperleyLiebReflectionSanity

open Published2.TemperleyLieb TemperleyLiebB CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k} {l m n : ℕ}

/-- A diagram goes to the diagram in which the points of the two edges are exchanged. -/
theorem reflect_single (a : Diagram m n) : ∃ b : Diagram n m,
    (∀ w, b.1 w = (a.1 w.swap).swap) ∧
      reflect δ m n (Finsupp.single a 1 : Diagram m n →₀ k) =
        (Finsupp.single b 1 : Diagram n m →₀ k) :=
  ⟨a.flip, fun _ => rfl, flipLin_single a 1⟩

/-- A cup goes to a cap. -/
theorem reflect_arcUp : reflect δ 0 2 (Finsupp.single Diagram.arcUp 1 : Diagram 0 2 →₀ k) =
    (Finsupp.single Diagram.arcDown 1 : Diagram 2 0 →₀ k) := by
  have h : Diagram.arcUp.flip = Diagram.arcDown := by decide
  exact (flipLin_single Diagram.arcUp 1).trans (by rw [h])

/-- The reflection of a composite is the composite of the reflections, in the other order. -/
theorem reflect_comp (f : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    (g : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    reflect δ l n (f ≫ g) = reflect δ m n g ≫ reflect δ l m f :=
  flipLin_compose δ f g

/-- The mirror image of the mirror image is the diagram itself. -/
theorem reflect_reflect (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    reflect δ n m (reflect δ m n f) = f :=
  flipLin_flipLin f

/-- The reflection as a linear map from the Temperley–Lieb algebra to itself. -/
noncomputable def dagger (δ : k) (n : ℕ) : TL k δ n →ₗ[k] TL k δ n :=
  reflect δ n n

/-- The reflection fixes the unit and the generators of the Temperley–Lieb algebra. -/
theorem dagger_one_gen : dagger δ n 1 = 1 ∧
    ∀ (i : ℕ) (h : i + 1 < n), dagger δ n (TL.gen k δ i h) = TL.gen k δ i h :=
  ⟨(flipLin_single (Diagram.id n) 1).trans (by rw [Diagram.flip_id]; rfl), TL.flip_gen⟩

/-- The reflection reverses products in the Temperley–Lieb algebra. -/
theorem dagger_mul (x y : TL k δ n) : dagger δ n (x * y) = dagger δ n y * dagger δ n x :=
  TL.flip_mul x y

/-- **Uniqueness**: the reflection is the only linear map from the Temperley–Lieb algebra to itself
that reverses products and fixes the unit and the generators. -/
theorem eq_dagger (σ : TL k δ n →ₗ[k] TL k δ n) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hone : σ 1 = 1) (hgen : ∀ (i : ℕ) (h : i + 1 < n), σ (TL.gen k δ i h) = TL.gen k δ i h) :
    σ = dagger δ n := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin k
      {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n), x = TL.gen k δ i hi} := by
    rw [TL.adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [hgen, dagger_one_gen.2]
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone, dagger_one_gen.1]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [hmul, dagger_mul, hx, hy]

/-- On the presented Temperley–Lieb algebra the reflection is `TemperleyLieb.dagger`. -/
theorem exists_dagger_eq (δ : k) (n : ℕ) :
    ∃ φ : _root_.TemperleyLieb k δ n ≃ₐ[k] TL k δ n,
      (∀ i : Fin (n - 1), φ (_root_.TemperleyLieb.e k δ n i) =
        TL.gen k δ i (Nat.add_lt_of_lt_sub i.2)) ∧
      ∀ x, φ (_root_.TemperleyLieb.dagger k δ n x).unop = dagger δ n (φ x) := by
  obtain ⟨f, hf⟩ := PresentedSanity.exists_algEquiv_diagram k δ n
  obtain ⟨g, hg⟩ := PresentedSanity.exists_algEquiv_temperleyLieb k δ n
  have h : ∀ i : Fin (n - 1), (g.symm.trans f) (_root_.TemperleyLieb.e k δ n i) =
      TL.gen k δ i (Nat.add_lt_of_lt_sub i.2) := fun i => by
    rw [AlgEquiv.trans_apply, ← hg, AlgEquiv.symm_apply_apply, hf]
  refine ⟨g.symm.trans f, h, fun x => ?_⟩
  let σ : TL k δ n →ₐ[k] (TL k δ n)ᵐᵒᵖ := AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv k).toLinearMap.comp (dagger δ n))
    (congrArg MulOpposite.op dagger_one_gen.1) fun x y => congrArg MulOpposite.op (dagger_mul x y)
  have hσ : (AlgHom.op (g.symm.trans f).toAlgHom).comp (_root_.TemperleyLieb.dagger k δ n) =
      σ.comp (g.symm.trans f).toAlgHom := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    have h1 : _root_.TemperleyLieb.dagger k δ n (_root_.TemperleyLieb.e k δ n i) =
        MulOpposite.op (_root_.TemperleyLieb.e k δ n i) := by
      rw [_root_.TemperleyLieb.dagger, _root_.TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
      rfl
    change MulOpposite.op ((g.symm.trans f)
      (_root_.TemperleyLieb.dagger k δ n (_root_.TemperleyLieb.e k δ n i)).unop) =
      MulOpposite.op (dagger δ n ((g.symm.trans f) (_root_.TemperleyLieb.e k δ n i)))
    rw [h1, MulOpposite.unop_op, h, dagger_one_gen.2]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun hσ x)

/-- On three strands the product of the two generators is not fixed: it goes to the product in the
other order, which is another element. -/
theorem dagger_gen_mul_gen [Nontrivial k] :
    dagger δ 3 (TL.gen k δ 0 (by decide) * TL.gen k δ 1 (by decide)) =
        TL.gen k δ 1 (by decide) * TL.gen k δ 0 (by decide) ∧
      dagger δ 3 (TL.gen k δ 0 (by decide) * TL.gen k δ 1 (by decide)) ≠
        TL.gen k δ 0 (by decide) * TL.gen k δ 1 (by decide) := by
  have h : dagger δ 3 (TL.gen k δ 0 (by decide) * TL.gen k δ 1 (by decide)) =
      TL.gen k δ 1 (by decide) * TL.gen k δ 0 (by decide) := by
    rw [dagger_mul, dagger_one_gen.2, dagger_one_gen.2]
  have h0 : ∀ h h', (Diagram.cupCap 0 h : Diagram 3 3).loops (Diagram.cupCap 1 h') = 0 := by decide
  have h1 : ∀ h h', (Diagram.cupCap 1 h : Diagram 3 3).loops (Diagram.cupCap 0 h') = 0 := by decide
  refine ⟨h, h.trans_ne fun h => ?_⟩
  rw [TL.gen_eq, TL.gen_eq, TL.basis_mul_basis, TL.basis_mul_basis, h0, h1, pow_zero, one_smul,
    one_smul] at h
  exact absurd ((TL.basis k δ 3).injective h) (by decide)

/-- The Markov trace does not change under the reflection. -/
theorem markovTrace_dagger (x : TL k δ n) :
    markovTrace k δ n (dagger δ n x) = markovTrace k δ n x :=
  markovTrace_flipLin x

end Published2.TemperleyLiebReflectionSanity
