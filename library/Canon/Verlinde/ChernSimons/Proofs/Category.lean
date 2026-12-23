/-
The modular category of a simple Lie algebra at a level, for the theory of Reshetikhin and Turaev.
-/
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.ReshetikhinTuraev.Tilting.Proofs.Positive
import Canon.TensorCat.LowRankClassification.Proofs.QuantumGroupModular

/-!
# The modular category of a simple Lie algebra at level `k`

* `Verlinde.exists_levelCategory`: at `s = exp(π i / (m (k + h^∨) D))` the category of the quantum
  group is modular for the braiding and twist of the R-matrix, it has finite direct sums, its
  simple objects are indexed by the weights of level `k` and their dimensions are Weyl's quotients
  of sines, so that the sum of their squares is a positive real number.
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The category of the quantum group of a simple Lie algebra at level `k`, also for `k = 0`: it
is modular for the braiding and the twist of the R-matrix, and it has the weights of level `k` as
its classes of simple objects, with Weyl's quotients of sines as their dimensions. -/
theorem exists_levelCategory (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index))) :
    ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsModular ℂ θ ∧
      ∃ (_ : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))))
        (e : C.levelWeights k ≃
          TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))),
        (∀ x : C.levelWeights k, TensorCat.ribbonScalarDim ℂ θ (e x).out =
          (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x : ℂ)) ∧
        ∃ w : ℝ, 0 < w ∧
          w = ∑ᶠ x : C.levelWeights k,
            C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x ^ 2 ∧
          (w : ℂ) = TensorCat.premodularDim ℂ θ := by
  have hκ : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ _
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by rw [hs, Nat.cast_add]
  obtain ⟨b, r, θ, hθ, hmod⟩ :=
    Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC _ hκ s hs'
  have hfus := hmod.1.1
  obtain ⟨a, -⟩ := hfus.abelian
  have : Limits.HasFiniteProducts (Tilting.quantumGroupCategory C (s ^ C.index)) :=
    a.has_finite_products
  have := Limits.HasFiniteBiproducts.of_hasFiniteProducts
    (C := Tilting.quantumGroupCategory C (s ^ C.index))
  refine ⟨b, r, this, θ, hθ, hmod, hmod.2.1, ?_⟩
  have hfin : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))) :=
    hmod.2.1
  have hα := Tilting.alcove_lacingNumber_mul_eq_levelWeights C hC k
  obtain ⟨-, hS, hI, hE⟩ := Tilting.quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs'
  rw [hα] at hS hI hE
  choose T hT using fun x : C.levelWeights k => (hS x.1 x.2).1
  have hsimple : ∀ x, Simple ((Tilting.quantumGroupCategory.functor C (s ^ C.index)).obj (T x)) :=
    fun x => (hS x.1 x.2).2 _ (hT x)
  let φ : C.levelWeights k →
      TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)) :=
    fun x => Quotient.mk _ ⟨_, hsimple x⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext
      (hI x.1 x.2 y.1 y.2 (T x) (T y) (hT x) (hT y) (Quotient.exact h)), fun a => ?_⟩
    induction a using Quotient.ind with | _ X =>
    obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hE X.1 X.2
    obtain ⟨e'⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C
      (s ^ C.index) hC.1 (hT ⟨x, hx⟩) hT'
    exact ⟨⟨x, hx⟩, Quotient.sound ⟨(Tilting.quantumGroupCategory.functor C (s ^ C.index)).mapIso
      ((Tilting.quantumGroupCategory.tilting C (s ^ C.index)).isoMk e') ≪≫ e.symm⟩⟩
  have hdim : ∀ x, TensorCat.ribbonScalarDim ℂ θ (Equiv.ofBijective φ hφ x).out =
      (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x : ℂ) := fun x => by
    obtain ⟨e⟩ := Quotient.exact (Quotient.out_eq (φ x))
    exact (TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e).trans
      ((Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj C s hθ (T x)).trans
        (Tilting.quantumGroupCategory.trace_id_eq_sinWeylDim C hC hκ hs' (hα.symm ▸ x.2) (hT x)))
  refine ⟨Equiv.ofBijective φ hφ, hdim, _, ?_, rfl, ?_⟩
  all_goals
    have : Finite (C.levelWeights k) := Finite.of_equiv _ (Equiv.ofBijective φ hφ).symm
    let : Fintype (C.levelWeights k) := Fintype.ofFinite _
    let : Fintype (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))) :=
      Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
  · have h0 : (0 : I → ℤ) ∈ C.levelWeights k :=
      hα ▸ Tilting.zero_mem_alcove_lacingNumber_mul hC hκ
    exact Finset.sum_pos'
      (fun x _ => sq_nonneg _)
      ⟨⟨0, h0⟩, Finset.mem_univ _, pow_pos (Tilting.sinWeylDim_pos_of_mem_levelWeights C hC k h0) 2⟩
  · rw [hmod.1.premodularDim_eq_sum, Complex.ofReal_sum,
      ← (Equiv.ofBijective φ hφ).sum_comp fun a => TensorCat.ribbonScalarDim ℂ θ a.out ^ 2]
    simp only [hdim, Complex.ofReal_pow]

end Verlinde
