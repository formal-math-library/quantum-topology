/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RepresentationTheory/Homological/Resolution.lean
  Copyright (c) 2022 Amelia Livingston. Authors: Amelia Livingston
-/
import Canon.RepresentationTheory.Homological.BarResolutionInt
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

namespace Rep

namespace barResolutionInt

open CategoryTheory Finsupp

variable {G : Type} [Group G]

/-! ### The terms: free abelian groups on tuples, acted on through the first coordinate -/

/-- The tuple `(g₀, g₁, …, gₙ)`, with `x = (g₁, …, gₙ)`, as an element of the term of degree `n`
of the bar resolution. -/
noncomputable def tuple {n : ℕ} (g₀ : G) (x : Fin n → G) :
    ((barResolutionInt G).complex.X n : Rep ℤ G) :=
  Finsupp.single x (MonoidAlgebra.single g₀ (1 : ℤ))

/-- The term of degree `n` is the free representation on the set of `n`-tuples, that is, the
direct sum of copies of the regular representation `ℤ[G]` indexed by `(g₁, …, gₙ)`. -/
theorem X_eq (n : ℕ) : (barResolutionInt G).complex.X n = Rep.free ℤ G (Fin n → G) := rfl

/-- The tuples `(g₀, g₁, …, gₙ)` as a basis of the term of degree `n` over `ℤ`. -/
noncomputable def tupleBasis (G : Type) [Group G] (n : ℕ) :
    Module.Basis (Σ _ : Fin n → G, G) ℤ ((barResolutionInt G).complex.X n : Rep ℤ G) :=
  Finsupp.basis fun _ : Fin n → G => MonoidAlgebra.basis G ℤ

/-- The term of degree `n` is the free abelian group on the `(n + 1)`-tuples: the basis vector
with index `((g₁, …, gₙ), g₀)` is the tuple `(g₀, g₁, …, gₙ)`. -/
theorem tupleBasis_apply {n : ℕ} (g₀ : G) (x : Fin n → G) :
    tupleBasis G n ⟨x, g₀⟩ = tuple g₀ x :=
  congrFun (Finsupp.coe_basis (R := ℤ) fun _ : Fin n → G => MonoidAlgebra.basis G ℤ) ⟨x, g₀⟩

/-- Different tuples are different elements. -/
theorem tuple_eq_tuple_iff {n : ℕ} (g₀ h₀ : G) (x y : Fin n → G) :
    tuple g₀ x = tuple h₀ y ↔ g₀ = h₀ ∧ x = y := by
  rw [← tupleBasis_apply, ← tupleBasis_apply, (tupleBasis G n).injective.eq_iff]
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A tuple is not zero. -/
theorem tuple_ne_zero {n : ℕ} (g₀ : G) (x : Fin n → G) : tuple g₀ x ≠ 0 := by
  rw [← tupleBasis_apply]
  exact (tupleBasis G n).ne_zero _

/-- The group acts on tuples through the first coordinate:
`g • (g₀, g₁, …, gₙ) = (g * g₀, g₁, …, gₙ)`. -/
theorem ρ_tuple {n : ℕ} (g g₀ : G) (x : Fin n → G) :
    ((barResolutionInt G).complex.X n).ρ g (tuple g₀ x) = tuple (g * g₀) x :=
  Representation.free_single_single g g₀ x 1

/-- The action is not the trivial one: an element `g ≠ 1` moves every tuple. -/
theorem ρ_tuple_ne {n : ℕ} {g : G} (hg : g ≠ 1) (g₀ : G) (x : Fin n → G) :
    ((barResolutionInt G).complex.X n).ρ g (tuple g₀ x) ≠ tuple g₀ x := by
  rw [ρ_tuple, Ne, tuple_eq_tuple_iff]
  rintro ⟨h, -⟩
  exact hg (mul_eq_right.mp h)

/-- Every tuple is a translate of a tuple with first entry `1`, so the tuples
`(1, g₁, …, gₙ)` generate the term of degree `n` as a `G`-module. -/
theorem tuple_eq_ρ {n : ℕ} (g₀ : G) (x : Fin n → G) :
    tuple g₀ x = ((barResolutionInt G).complex.X n).ρ g₀ (tuple 1 x) := by
  rw [ρ_tuple, mul_one]

/-- The terms are projective `G`-modules. -/
theorem projective_X (n : ℕ) : Projective ((barResolutionInt G).complex.X n) := inferInstance

/-! ### The differential -/

/-- The formula for the differential on tuples: the first term multiplies `g₀` into `g₁`, the
term with index `j` multiplies the entries `gⱼ₊₁` and `gⱼ₊₂` with sign `(-1) ^ (j + 1)`, and the
last one (`j = n`) deletes the last entry with sign `(-1) ^ (n + 1)`. -/
theorem d_tuple (n : ℕ) (g₀ : G) (x : Fin (n + 1) → G) :
    ((barResolutionInt G).complex.d (n + 1) n).hom (tuple g₀ x) =
      tuple (g₀ * x 0) (fun i => x i.succ) +
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) • tuple g₀ (j.contractNth (· * ·) x) := by
  have h1 : ((barResolutionInt G).complex.d (n + 1) n).hom (tuple 1 x) =
      tuple (x 0) (fun i => x i.succ) +
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) • tuple 1 (j.contractNth (· * ·) x) := by
    have h := Rep.barComplex.d_single (k := ℤ) n x
    rw [← Rep.barComplex.d_def] at h
    refine h.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (by rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] :
      ((-1 : ℤ) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) x)
        (MonoidAlgebra.single (1 : G) (1 : ℤ)) = _)).symm
  rw [tuple_eq_ρ g₀ x, hom_comm_apply, h1, map_add, map_sum, ρ_tuple]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, ρ_tuple, mul_one]

/-- In degree one, `∂ (g₀, g₁) = (g₀ * g₁) - (g₀)`. -/
theorem d_one_tuple (g₀ g₁ : G) :
    ((barResolutionInt G).complex.d 1 0).hom (tuple g₀ ![g₁]) =
      tuple (g₀ * g₁) ![] - tuple g₀ ![] := by
  rw [d_tuple, Fin.sum_univ_one]
  have h1 : (fun i : Fin 0 => (![g₁] : Fin 1 → G) i.succ) = ![] := by funext i; exact i.elim0
  have h2 : Fin.contractNth (0 : Fin 1) (· * ·) ![g₁] = ![] := by funext i; exact i.elim0
  rw [h1, h2]
  simp [sub_eq_add_neg]

/-- In degree two, `∂ (g₀, g₁, g₂) = (g₀ * g₁, g₂) - (g₀, g₁ * g₂) + (g₀, g₁)`. -/
theorem d_two_tuple (g₀ g₁ g₂ : G) :
    ((barResolutionInt G).complex.d 2 1).hom (tuple g₀ ![g₁, g₂]) =
      tuple (g₀ * g₁) ![g₂] - tuple g₀ ![g₁ * g₂] + tuple g₀ ![g₁] := by
  rw [d_tuple, Fin.sum_univ_two]
  have h1 : (fun i : Fin 1 => (![g₁, g₂] : Fin 2 → G) i.succ) = ![g₂] := by
    funext i; fin_cases i; rfl
  have h2 : Fin.contractNth (0 : Fin 2) (· * ·) ![g₁, g₂] = ![g₁ * g₂] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have h3 : Fin.contractNth (1 : Fin 2) (· * ·) ![g₁, g₂] = ![g₁] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  rw [h1, h2, h3]
  simp [sub_eq_add_neg, add_assoc]

/-- In degree three,
`∂ (g₀, g₁, g₂, g₃) = (g₀ * g₁, g₂, g₃) - (g₀, g₁ * g₂, g₃) + (g₀, g₁, g₂ * g₃) - (g₀, g₁, g₂)`. -/
theorem d_three_tuple (g₀ g₁ g₂ g₃ : G) :
    ((barResolutionInt G).complex.d 3 2).hom (tuple g₀ ![g₁, g₂, g₃]) =
      tuple (g₀ * g₁) ![g₂, g₃] - tuple g₀ ![g₁ * g₂, g₃] + tuple g₀ ![g₁, g₂ * g₃] -
        tuple g₀ ![g₁, g₂] := by
  rw [d_tuple, Fin.sum_univ_three]
  have h1 : (fun i : Fin 2 => (![g₁, g₂, g₃] : Fin 3 → G) i.succ) = ![g₂, g₃] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (0 : Fin 3) (· * ·) ![g₁, g₂, g₃] = ![g₁ * g₂, g₃] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have h3 : Fin.contractNth (1 : Fin 3) (· * ·) ![g₁, g₂, g₃] = ![g₁, g₂ * g₃] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have h4 : Fin.contractNth (2 : Fin 3) (· * ·) ![g₁, g₂, g₃] = ![g₁, g₂] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  rw [h1, h2, h3, h4]
  simp [sub_eq_add_neg, add_assoc]

/-- The differential in degree one is not zero on `(1, g)` when `g ≠ 1`. -/
theorem d_one_tuple_ne_zero {g : G} (hg : g ≠ 1) :
    ((barResolutionInt G).complex.d 1 0).hom (tuple 1 ![g]) ≠ 0 := by
  rw [d_one_tuple, one_mul, sub_ne_zero, Ne, tuple_eq_tuple_iff]
  rintro ⟨h, -⟩
  exact hg h

/-- The tuple `(1, 1)` is a cycle, as `∂ (1, 1) = (1) - (1)`. -/
theorem d_one_tuple_one_one :
    ((barResolutionInt G).complex.d 1 0).hom (tuple (1 : G) ![1]) = 0 := by
  rw [d_one_tuple, one_mul, sub_self]

/-- The cycle `(1, 1)` is a boundary: `∂ (1, 1, 1) = (1, 1) - (1, 1) + (1, 1) = (1, 1)`. So the
last term of the differential, which deletes the last entry, counts: without it `(1, 1, 1)`
would be sent to zero. -/
theorem d_two_tuple_one_one_one :
    ((barResolutionInt G).complex.d 2 1).hom (tuple (1 : G) ![1, 1]) = tuple 1 ![1] := by
  rw [d_two_tuple, one_mul, sub_self, zero_add]

/-- For an involution `s`, `∂ (1, s, s) = (s, s) - (1, 1) + (1, s)`. -/
theorem d_two_tuple_of_mul_self {s : G} (hs : s * s = 1) :
    ((barResolutionInt G).complex.d 2 1).hom (tuple 1 ![s, s]) =
      tuple s ![s] - tuple 1 ![1] + tuple 1 ![s] := by
  rw [d_two_tuple, one_mul, hs]

/-- Two consecutive differentials compose to zero. -/
theorem d_comp_d (n : ℕ) :
    (barResolutionInt G).complex.d (n + 2) (n + 1) ≫ (barResolutionInt G).complex.d (n + 1) n =
      0 :=
  (barResolutionInt G).complex.d_comp_d _ _ _

/-! ### The augmentation -/

/-- The augmentation `P 0 ⟶ ℤ` of the bar resolution: the component in degree zero of the map
from the complex to `ℤ` placed in degree zero. -/
noncomputable def augmentation (G : Type) [Group G] :
    (barResolutionInt G).complex.X 0 ⟶ Rep.trivial ℤ G ℤ :=
  ((barResolutionInt G).complex.toSingle₀Equiv _ (barResolutionInt G).π).1

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's isomorphism from the free representation on `m`-tuples to `ℤ[G ^ (m + 1)]` with
the diagonal action, on a basis element: `(g; f₁, …, fₘ)` goes to the tuple of the partial
products `(g, g * f₁, g * f₁ * f₂, …)`. -/
theorem diagonalSuccIsoFree_inv_single (m : ℕ) (f : Fin m → G) (g : G) (r : ℤ) :
    (diagonalSuccIsoFree ℤ G m).inv.hom (single f (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single (g • Fin.partialProd f) r := by
  simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have step1 : (Hom.hom (leftRegularTensorTrivialIsoFree ℤ G (Fin m → G)).inv)
      (single f (.single g r)) = .single g 1 ⊗ₜ[ℤ] .single f r :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single f g r
  rw [step1]
  simp only [mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V,
    Functor.mapIso_inv, tensor_V, tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
    MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
  have key₁ := Representation.linearizeMap_single (k := ℤ)
    (Action.diagonalSuccIsoTensorTrivial G m).inv (g, f) ((1 : ℤ) * r)
  have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := ℤ)
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin m → G)) g f 1 r
  refine ((congrArg (fun z => (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial G m).inv) z) key₂).trans key₁).trans ?_
  rw [one_mul]
  exact congrArg (fun y => MonoidAlgebra.single y r)
    (Action.diagonalSuccIsoTensorTrivial_inv_hom_apply g f)

/-- The augmentation is Mathlib's augmentation of `ℤ[G]` transported to the term of degree
zero of the bar resolution. -/
theorem augmentation_eq :
    augmentation G = (diagonalSuccIsoFree ℤ G 0).inv ≫ standardComplex.ε ℤ G := by
  have h : (barResolutionInt G).π =
      (barComplex.isoStandardComplex ℤ G).hom ≫
        ((standardComplex ℤ G).toSingle₀Equiv _).symm
          ⟨standardComplex.ε ℤ G, standardComplex.d_comp_ε ℤ G⟩ := rfl
  unfold augmentation
  rw [h]
  simp only [ChainComplex.toSingle₀Equiv, Equiv.coe_fn_mk, HomologicalComplex.comp_f]
  erw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- The augmentation sends every basis element `(g₀)` of `P 0` to `1`. -/
theorem augmentation_tuple (g₀ : G) (x : Fin 0 → G) :
    (augmentation G).hom (tuple g₀ x) = (1 : ℤ) := by
  rw [augmentation_eq]
  change (standardComplex.ε ℤ G).hom ((diagonalSuccIsoFree ℤ G 0).inv.hom
    (single x (MonoidAlgebra.single g₀ (1 : ℤ)))) = 1
  rw [diagonalSuccIsoFree_inv_single]
  simp [standardComplex.ε]

/-- The augmentation kills the image of the first differential. -/
theorem d_comp_augmentation : (barResolutionInt G).complex.d 1 0 ≫ augmentation G = 0 :=
  ((barResolutionInt G).complex.toSingle₀Equiv _ (barResolutionInt G).π).2

/-- The augmentation is an epimorphism of `G`-modules. -/
theorem epi_augmentation : Epi (augmentation G) := by
  unfold augmentation
  exact (inferInstance : Epi ((barResolutionInt G).π.f 0))

/-! ### It is a resolution -/

/-- The complex is exact in every positive degree. -/
theorem exactAt_succ (n : ℕ) : (barResolutionInt G).complex.ExactAt (n + 1) :=
  (barResolutionInt G).complex_exactAt_succ n

/-- The map from the complex to `ℤ` in degree zero is a quasi-isomorphism. -/
theorem quasiIso_π : QuasiIso (barResolutionInt G).π := inferInstance

/-- Modulo the image of the first differential, every element `x` of `P 0` is the multiple
`ε x • (1)` of the tuple `(1)`. -/
theorem exists_d_one_eq_sub (x : ((barResolutionInt G).complex.X 0 : Rep ℤ G)) :
    ∃ y : ((barResolutionInt G).complex.X 1 : Rep ℤ G),
      ((barResolutionInt G).complex.d 1 0).hom y =
        x - ((augmentation G).hom x : ℤ) • tuple (1 : G) ![] := by
  have hx : x ∈ Submodule.span ℤ (Set.range (tupleBasis G 0)) := by
    rw [(tupleBasis G 0).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨x, g⟩, rfl⟩ := ha
    refine ⟨tuple 1 ![g], ?_⟩
    rw [tupleBasis_apply, augmentation_tuple, one_smul, d_one_tuple, one_mul]
    congr 2
    exact Subsingleton.elim _ _
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    refine ⟨y + z, ?_⟩
    rw [map_add, hy, hz, map_add, add_smul]
    abel
  | smul c a _ ha =>
    obtain ⟨y, hy⟩ := ha
    refine ⟨c • y, ?_⟩
    rw [map_zsmul, hy, map_zsmul, smul_sub, smul_assoc]

/-- Exactness at `P 0`: an element killed by the augmentation is a boundary. -/
theorem exists_d_one_eq_of_augmentation_eq_zero
    (x : ((barResolutionInt G).complex.X 0 : Rep ℤ G)) (hx : (augmentation G).hom x = (0 : ℤ)) :
    ∃ y : ((barResolutionInt G).complex.X 1 : Rep ℤ G),
      ((barResolutionInt G).complex.d 1 0).hom y = x := by
  obtain ⟨y, hy⟩ := exists_d_one_eq_sub x
  refine ⟨y, ?_⟩
  rw [hy, hx, zero_smul, sub_zero]

/-! ### Cochains: homomorphisms out of the terms are functions on tuples -/

/-- A homomorphism of `G`-modules out of the term of degree `n` is determined by its values on
the tuples `(1, g₁, …, gₙ)`, which can be prescribed freely. -/
noncomputable def homEquiv (n : ℕ) (A : Rep ℤ G) :
    ((barResolutionInt G).complex.X n ⟶ A) ≃+ ((Fin n → G) → A) :=
  AddEquiv.mk (Rep.freeLiftLEquiv ℤ G (Fin n → G) A).toEquiv
    (Rep.freeLiftLEquiv ℤ G (Fin n → G) A).map_add

/-- The function attached to a homomorphism `h` is `(g₁, …, gₙ) ↦ h (1, g₁, …, gₙ)`. -/
theorem homEquiv_apply (n : ℕ) (A : Rep ℤ G) (h : (barResolutionInt G).complex.X n ⟶ A)
    (x : Fin n → G) : homEquiv n A h x = h.hom (tuple 1 x) := rfl

section

attribute [local instance 2000] Rep.instLinear

/-- The cohomology of `G` with coefficients in a `G`-module `A` is the cohomology of the complex
of homomorphisms from the bar resolution to `A`. -/
theorem nonempty_groupCohomology_iso (A : Rep ℤ G) (n : ℕ) :
    Nonempty (groupCohomology A n ≅
      ((barResolutionInt G).complex.linearYonedaObj ℤ A).homology n) :=
  ⟨groupCohomologyIso A n (barResolutionInt G)⟩

end

end barResolutionInt

end Rep
