/-
Tests of first-order deformations of representations.
-/
import Canon.Lemmas.LinearAlgebraicGroup.DualNumbers
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Published3.CharacterVariety.FirstOrderDeformation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# First-order deformations, tested

The representations in `G(ℂ[ε])` that reduce to `ρ` for `ε = 0` are the deformations `(1 + ε u) ρ`,
each for one cocycle `u`. For a Zariski closed group `G` the elements of `G(ℂ[ε])` are the points of
`G` in the sense of algebraic geometry. The conjugates of `ρ` among the deformations belong to the
coboundaries. A representation of a free group is deformed freely on the generators.
-/

namespace Published3.FirstOrderDeformationSanity

open LinearAlgebraicGroup Matrix TrivSqZeroExt
open scoped DualNumber Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

variable {Γ n : Type*} [Group Γ] [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {ρ : Γ →* G}

/-- A matrix over the dual numbers in terms of its two parts. -/
theorem dualNumberPoint_eq (X : Matrix n n ℂ) (g : GL n ℂ) :
    dualNumberPoint X g = of fun i j => inl (g i j) + inr ((X * g.1) i j) := by
  rw [dualNumberPoint, one_add_mul, smul_mul_assoc, ← Matrix.map_mul]
  ext i j <;> simp [algebraMap_eq_inl]

theorem map_fst_dualNumberPoint (X : Matrix n n ℂ) (g : GL n ℂ) :
    (dualNumberPoint X g).map fst = g.1 := by
  rw [dualNumberPoint_eq]
  ext
  simp

theorem map_snd_dualNumberPoint (X : Matrix n n ℂ) (g : GL n ℂ) :
    (dualNumberPoint X g).map snd = X * g.1 := by
  rw [dualNumberPoint_eq]
  ext
  simp

/-- The two matrices are determined by the matrix over the dual numbers. -/
theorem dualNumberPoint_inj {X Y : Matrix n n ℂ} {g h : GL n ℂ} :
    dualNumberPoint X g = dualNumberPoint Y h ↔ X = Y ∧ g = h := by
  refine ⟨fun e => ?_, fun ⟨hX, hg⟩ => hX ▸ hg ▸ rfl⟩
  have hg : g = h := Units.ext (by rw [← map_fst_dualNumberPoint X, e, map_fst_dualNumberPoint])
  have hX := congrArg (·.map snd) e
  simp only [map_snd_dualNumberPoint, hg] at hX
  exact ⟨h.mul_left_inj.1 hX, hg⟩

/-- The product with a matrix without `ε`. -/
theorem dualNumberPoint_mul_map (X : Matrix n n ℂ) (g h : GL n ℂ) :
    dualNumberPoint X g * h.1.map (algebraMap ℂ ℂ[ε]) = dualNumberPoint X (g * h) := by
  rw [dualNumberPoint, dualNumberPoint, mul_assoc, ← Matrix.map_mul, Units.val_mul]

/-- The entries of a deformation: those of `ρ` and, in front of `ε`, those of the product of the
cocycle with `ρ`. -/
theorem firstOrderDeformation_apply (u : adjointCocycles ρ) (g : Γ) (i j : n) :
    (firstOrderDeformation u g).1 i j = inl ((ρ g).1 i j) + inr (((u.1 g).1 * (ρ g).1.1) i j) :=
  congrFun (congrFun (dualNumberPoint_eq (u.1 g).1 (ρ g).1) i) j

/-- For `ε = 0` a deformation of `ρ` is `ρ`. -/
theorem map_fst_firstOrderDeformation (u : adjointCocycles ρ) (g : Γ) :
    (firstOrderDeformation u g).1.1.map fst = (ρ g).1.1 :=
  map_fst_dualNumberPoint _ _

/-- **Every representation in `G(ℂ[ε])` that is `ρ` for `ε = 0` is the deformation of `ρ` by exactly
one cocycle.** -/
theorem existsUnique_firstOrderDeformation (ψ : Γ →* dualNumberPoints G)
    (hψ : ∀ g, (ψ g).1.1.map fst = (ρ g).1.1) :
    ∃! u : adjointCocycles ρ, firstOrderDeformation u = ψ := by
  have h (g : Γ) : ∃ X : lieAlgebra G, (ψ g).1.1 = dualNumberPoint X.1 (ρ g).1 := by
    obtain ⟨X, hX, h, -, e⟩ := (ψ g).2
    refine ⟨⟨X, hX⟩, e.trans (congrArg _ (Units.ext ?_))⟩
    rw [← hψ, e, map_fst_dualNumberPoint]
  choose u hu using h
  refine ⟨⟨u, fun g h => ?_⟩, MonoidHom.ext fun g => Subtype.ext (Units.ext (hu g).symm),
    fun v hv => Subtype.ext (funext fun g => Subtype.ext ?_)⟩
  · have e := hu (g * h)
    rw [map_mul, Subgroup.coe_mul, Units.val_mul, hu, hu, dualNumberPoint_mul] at e
    exact (dualNumberPoint_inj.1 e).1.symm
  · refine (dualNumberPoint_inj (g := (ρ g).1) (h := (ρ g).1).1 ?_).1
    rw [← hu, ← hv]
    rfl

/-- A matrix over the dual numbers is a point of the algebraic group `G`: evaluation at this matrix
is a homomorphism from the regular functions to the dual numbers that kills the functions that
vanish on `G`. -/
def IsPoint (G : Subgroup (GL n ℂ)) (P : Matrix n n ℂ[ε]) : Prop :=
  ∃ φ : regularFunctions n ℂ →ₐ[ℂ] ℂ[ε],
    (∀ i j, φ ⟨_, entry_mem_regularFunctions ℂ i j⟩ = P i j) ∧
      ∀ f : regularFunctions n ℂ, (∀ g ∈ G, f.1 g = 0) → φ f = 0

/-- Translation of regular functions. -/
def translate (h : GL n ℂ) : regularFunctions n ℂ →ₐ[ℂ] regularFunctions n ℂ where
  toFun f := ⟨fun g => f.1 (g * h), translate_right_mem_regularFunctions h f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The elements of `G` act on its points. -/
theorem IsPoint.mul {P : Matrix n n ℂ[ε]} (hP : IsPoint G P) {h : GL n ℂ} (hh : h ∈ G) :
    IsPoint G (P * h.1.map (algebraMap ℂ ℂ[ε])) := by
  obtain ⟨φ, h1, h2⟩ := hP
  refine ⟨φ.comp (translate h), fun i j => ?_,
    fun f hf => h2 (translate h f) fun g hg => hf _ (mul_mem hg hh)⟩
  have e : translate h ⟨_, entry_mem_regularFunctions ℂ i j⟩ =
      ∑ k, h.1 k j • (⟨_, entry_mem_regularFunctions ℂ i k⟩ : regularFunctions n ℂ) := by
    refine Subtype.ext (funext fun g => ?_)
    change (g.1 * h.1) i j = _
    simp [Matrix.mul_apply, mul_comm]
  rw [AlgHom.comp_apply, e, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, h1, Matrix.map_apply, Algebra.smul_def, mul_comm]

/-- The part without `ε` of the evaluation at a point. -/
theorem fst_eq {φ : regularFunctions n ℂ →ₐ[ℂ] ℂ[ε]} {P : Matrix n n ℂ[ε]} {g : GL n ℂ}
    (h : ∀ i j, φ ⟨_, entry_mem_regularFunctions ℂ i j⟩ = P i j) (hg : P.map fst = g.1)
    (f : regularFunctions n ℂ) : fst (φ f) = f.1 g := by
  have h1 : (inlAlgHom ℂ ℂ ℂ).comp ((fstHom ℂ ℂ ℂ).comp φ) =
      (inlAlgHom ℂ ℂ ℂ).comp ((Pi.evalAlgHom ℂ _ g).comp (regularFunctions n ℂ).val) :=
    dualNumber_point_ext fun i j => congrArg inl (by
      change fst (φ _) = g.1 i j
      rw [h, ← hg]
      rfl)
  simpa using congrArg fst (DFunLike.congr_fun h1 f)

/-- **The elements of `G(ℂ[ε])` are the points of `G` with values in the dual numbers**, for a
Zariski closed group `G`. -/
theorem mem_dualNumberPoints_iff (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (P : GL n ℂ[ε]) : P ∈ dualNumberPoints G ↔ IsPoint G P.1 := by
  have hentry (X : Matrix n n ℂ) (i j : n) : dualNumberPoint X 1 i j =
      inl ((1 : Matrix n n ℂ) i j) + inr (X i j) := by
    rw [dualNumberPoint_eq, Units.val_one, mul_one]
    rfl
  constructor
  · rintro ⟨X, hX, g, hg, e⟩
    obtain ⟨φ, h1, h2, h3⟩ := (mem_lieAlgebra_iff_exists_dualNumber hG X).1 hX
    have hp : IsPoint G (dualNumberPoint X 1) := by
      refine ⟨φ, fun i j => TrivSqZeroExt.ext ?_ ?_, h2⟩
      · rw [h1, hentry]
        simp
      · rw [h3, hentry]
        simp
    have h4 := hp.mul hg
    rwa [dualNumberPoint_mul_map, one_mul, ← e] at h4
  · intro hP
    let g : GL n ℂ := GeneralLinearGroup.map (fstHom ℂ ℂ ℂ).toRingHom P
    have hg : g ∈ G := by
      obtain ⟨φ, h1, h2⟩ := hP
      obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).1 hG
      refine hS.ge fun f hf => ?_
      rw [← fst_eq h1 (g := g) rfl, h2 f fun h hh => hS.le hh f hf, fst_zero]
    let X := P.1.map snd * g⁻¹.1
    have e : P.1 = dualNumberPoint X g := by
      rw [dualNumberPoint_eq, mul_assoc, Units.inv_mul, mul_one]
      ext i j <;> simp [g]
    refine ⟨X, ?_, g, hg, e⟩
    obtain ⟨φ, h1, h2⟩ := hP.mul (inv_mem hg)
    rw [e, dualNumberPoint_mul_map, mul_inv_cancel] at h1
    refine (mem_lieAlgebra_iff_exists_dualNumber hG X).2
      ⟨φ, fst_eq h1 (map_fst_dualNumberPoint X 1), h2, fun i j => ?_⟩
    rw [h1, hentry]
    simp

/-- The deformation by `u` is the conjugate of `ρ` by `1 + ε X` exactly when `u` is the coboundary
`g ↦ X - ρ(g) X ρ(g)⁻¹`. -/
theorem firstOrderDeformation_eq_conj_iff (u : adjointCocycles ρ) (X : Matrix n n ℂ) :
    (∀ g, (firstOrderDeformation u g).1.1 * dualNumberPoint X 1 =
        dualNumberPoint X 1 * dualNumberPoint 0 (ρ g).1) ↔
      ∀ g, (u.1 g).1 = X - (ρ g).1.1 * X * (ρ g)⁻¹.1.1 := by
  refine forall_congr' fun g => ?_
  change dualNumberPoint (u.1 g).1 (ρ g).1 * _ = _ ↔ _
  rw [dualNumberPoint_mul, dualNumberPoint_mul, dualNumberPoint_inj, mul_one, one_mul, mul_zero,
    zero_mul, add_zero, eq_sub_iff_add_eq]
  exact and_iff_left rfl

/-- On a free group there is exactly one cocycle with given values on the generators. -/
theorem existsUnique_adjointCocycles_of_freeGroup {ι : Type*} (σ : FreeGroup ι →* G)
    (X : ι → lieAlgebra G) : ∃! u : adjointCocycles σ, ∀ i, u.1 (FreeGroup.of i) = X i := by
  have hY (i : ι) : ∃ Y : dualNumberPoints G, Y.1.1 = dualNumberPoint (X i).1 (σ (.of i)).1 := by
    have h : IsNilpotent ((ε : ℂ[ε]) • (X i).1.map (algebraMap ℂ ℂ[ε])) :=
      ⟨2, by rw [pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps, zero_smul]⟩
    exact ⟨⟨h.isUnit_one_add.unit * GeneralLinearGroup.map (algebraMap ℂ ℂ[ε]) _,
      _, (X i).2, _, (σ (.of i)).2, rfl⟩, rfl⟩
  choose Y hY using hY
  have hψ (g : FreeGroup ι) : (FreeGroup.lift Y g).1.1.map fst = (σ g).1.1 := by
    have h : (GeneralLinearGroup.map (fstHom ℂ ℂ ℂ).toRingHom).comp
        ((dualNumberPoints G).subtype.comp (FreeGroup.lift Y)) = G.subtype.comp σ :=
      FreeGroup.ext_hom _ _ fun i => Units.ext (by
        change (FreeGroup.lift Y (.of i)).1.1.map fst = _
        rw [FreeGroup.lift_apply_of, hY, map_fst_dualNumberPoint]
        rfl)
    exact congrArg Units.val (DFunLike.congr_fun h g)
  obtain ⟨u, hu, huniq⟩ := existsUnique_firstOrderDeformation (FreeGroup.lift Y) hψ
  have h (v : adjointCocycles σ) (i : ι) : v.1 (.of i) = X i ↔
      firstOrderDeformation v (.of i) = Y i := by
    rw [Subtype.ext_iff, Subtype.ext_iff, Units.ext_iff, hY]
    exact (dualNumberPoint_inj.trans (and_iff_left rfl)).symm
  refine ⟨u, fun i => (h u i).2 (by rw [hu, FreeGroup.lift_apply_of]), fun v hv => huniq v ?_⟩
  exact FreeGroup.ext_hom _ _ fun i => ((h v i).1 (hv i)).trans FreeGroup.lift_apply_of.symm

end

end Published3.FirstOrderDeformationSanity
