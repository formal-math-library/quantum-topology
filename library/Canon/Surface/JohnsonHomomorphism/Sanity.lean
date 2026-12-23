/-
Tests for the Johnson homomorphism.
-/
import Canon.Surface.JohnsonHomomorphism
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.GroupTheory.JohnsonExample
import Canon.Lemmas.FurtherTheory.Johnson.GenusTwo
import Canon.Lemmas.FurtherTheory.JohnsonPushSign
import Canon.Lemmas.FurtherTheory.JohnsonPushSurface
import Canon.Lemmas.FurtherTheory.JohnsonSeparating
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.StableMappingClass.Johnson.ValueMap
import Canon.Lemmas.Surface.JohnsonHomomorphism
import Canon.Lemmas.Surface.JohnsonSeparatingTwist
import Canon.Lemmas.Surface.JohnsonValue
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Manifold.HomologyIntersectionForm.Witnesses.Annulus
import Canon.Manifold.HomologyIntersectionForm.Sanity

/-!
# Tests for `Surface.IsJohnsonHomomorphism`

* On the free group of rank six with the symplectic form, the automorphism multiplying `bᵢ` by
  `⁅aⱼ, aₖ⁆` has the value `a₁ ∧ a₂ ∧ a₃`, and no other multiple of it.
* The duality: `a ∧ b ∧ c` sends `x` to `Q(a,x) b∧c + Q(b,x) c∧a + Q(c,x) a∧b`.
* The identity has the value zero and a composition has the sum of the values.
* Loops multiply in the order in which they are travelled.
* The annulus: the trivial homomorphism is a Johnson homomorphism, the first homology not zero.
* The interval, a manifold of the wrong dimension, has none.
* In genus two, the bounding pair map of `a₂` and `⁅a₁, b₁⁆ a₂` fixes the boundary word and has
  the value `-(a₁ ∧ b₁ ∧ a₂)`, up to the sign of the form; the separating twist along `⁅a₁, b₁⁆`
  fixes it and has the value zero, which differs.
* On a surface whose group is free on classes in which the form is `± 1` times the symplectic
  one there is at most one Johnson homomorphism, with those values on maps which act so.
* On every surface of genus `g` with one boundary circle, and there are such surfaces, the form is
  unique and symplectic up to sign in a boundary frame, any form may be used in place of some
  form, there is exactly one Johnson homomorphism, and it does not depend on the point of the
  circle; the opposite orientation, whose form is the negative one, negates the values.
* On real surfaces of every genus with one boundary circle, the push along a loop `u` is in the
  Torelli group and has the value `[u] ∧ ω`, and a twist along the circle, not trivial, has the
  value zero. In genus two the push along `a₁` has the value `a₁ ∧ a₂ ∧ b₂ ≠ 0`, so the inverse
  of the homomorphism is not one.
* On every surface of genus two a bounding pair map in the Torelli group has the value
  `± (b₁ ∧ a₁ ∧ b₂)`.
* On every surface, for every split of the genus, a separating twist has the value zero.
* Equivariance: a conjugate has the value transported by the map on the first homology.
* The link with `Surface.OneBoundary.IsJohnsonHom`: the first Johnson homomorphism of the
  automorphism that `θ` induces sends a class to the commutators which give the value.
-/

noncomputable section

namespace Surface.JohnsonHomomorphismSanity

open scoped Manifold ContDiff commutatorElement
open CategoryTheory AlgebraicTopology Set

section Value

open JohnsonExample

/-- **The duality** `Λ³A ⊆ A ⊗ Λ²A → Hom(A, Λ²A)`, `a` standing for `Q(a, ·)`: the contraction
in the definition sends `x` to `Q(a,x) b∧c + Q(b,x) c∧a + Q(c,x) a∧b` at `a ∧ b ∧ c`. -/
theorem contractLeft_wedge_three {A : Type*} [AddCommGroup A] [Module ℤ A]
    (Q : LinearMap.BilinForm ℤ A) (a b c x : A) :
    CliffordAlgebra.contractLeft (Q.flip x)
        ((exteriorPower.ιMulti ℤ 3 ![a, b, c] : ⋀[ℤ]^3 A) : ExteriorAlgebra ℤ A) =
      Q a x • (ExteriorAlgebra.ι ℤ b * ExteriorAlgebra.ι ℤ c) +
        Q b x • (ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ a) +
        Q c x • (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) := by
  have hca : ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ a =
      -(ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ c) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c a)
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one]
  rw [show (![a, b, c] : Fin 3 → A) 1 = b from rfl,
    show (![a, b, c] : Fin 3 → A) (Fin.succ 1) = c from rfl, hca]
  simp only [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    mul_sub, smul_neg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  abel

/-- **The value of a known example**: `a₁ ∧ a₂ ∧ a₃`. -/
theorem isJohnsonValue_theta : IsJohnsonValue cls form theta wedge := fun x =>
  ⟨3, leftFactor x, rightFactor, theta_mul_inv_mem x, sum_factors_eq x⟩

/-- **No other multiple**, in particular not the negative, is the value of the example. -/
theorem eq_one_of_isJohnsonValue_smul {k : ℤ}
    (h : IsJohnsonValue cls form theta (k • wedge : ⋀[ℤ]^3 (Fin 6 → ℤ))) : k = 1 := by
  obtain ⟨n, y, z, h1, h2⟩ := h (FreeGroup.of 3)
  exact eq_one_of_displacement h1 h2

end Value

section Laws

variable {G A : Type*} [Group G] [AddCommGroup A] [Module ℤ A] {h : G → A}
  {Q : LinearMap.BilinForm ℤ A}

/-- The value of the identity is zero. -/
theorem isJohnsonValue_id : IsJohnsonValue h Q id 0 := fun x =>
  ⟨0, Fin.elim0, Fin.elim0, by simp [-Subgroup.lowerCentralSeries_succ], by simp⟩

/-- **Additivity**: the value of a composition is the sum of the values. -/
theorem isJohnsonValue_comp {θ θ' : G →* G} {t t' : ⋀[ℤ]^3 A} (hθ : IsJohnsonValue h Q θ t)
    (hθ' : IsJohnsonValue h Q θ' t') : IsJohnsonValue h Q (θ'.comp θ) (t + t') := by
  set L := (⊤ : Subgroup G).lowerCentralSeries 2 with hL
  let p := QuotientGroup.mk' L
  have hprod : ∀ {n : ℕ} (y z : Fin n → G),
      (List.ofFn fun i => ⁅y i, z i⁆).prod ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := fun y z =>
    list_prod_mem fun g hg => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcen : ∀ c ∈ (⊤ : Subgroup G).lowerCentralSeries 1, ∀ g, Commute (p c) (p g) :=
    fun c hc g => commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement p c g).symm.trans
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator hc (Subgroup.mem_top g)))
  have hfix : ∀ g, ∃ c ∈ (⊤ : Subgroup G).lowerCentralSeries 1, p (θ' g) = p c * p g := by
    intro g
    obtain ⟨n, y, z, hm, -⟩ := hθ' g
    refine ⟨_, hprod y z, ?_⟩
    have e : p (θ' g * g⁻¹ * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 hm
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have hcomm : ∀ a b, p ⁅θ' a, θ' b⁆ = p ⁅a, b⁆ := fun a b => by
    obtain ⟨c, hc, ec⟩ := hfix a
    obtain ⟨d, hd, ed⟩ := hfix b
    have k : ∀ c ∈ (⊤ : Subgroup G).lowerCentralSeries 1, ∀ u v,
        ⁅p c * p u, p v⁆ = ⁅p u, p v⁆ := fun c hc u v => by
      have e : ⁅p c * p u, p v⁆ = p c * p ⁅u, v⁆ * (p c)⁻¹ * ⁅p c, p v⁆ := by
        rw [map_commutatorElement]; simp only [commutatorElement_def]; group
      rw [e, (hcen c hc _).eq, mul_inv_cancel_right, (hcen c hc v).commutator_eq, mul_one,
        map_commutatorElement]
    rw [map_commutatorElement, map_commutatorElement, ec, ed, ← map_mul p d b, k c hc, map_mul]
    rw [← commutatorElement_inv, k d hd, commutatorElement_inv]
  intro x
  obtain ⟨n, y, z, hm, hs⟩ := hθ x
  obtain ⟨n', y', z', hm', hs'⟩ := hθ' x
  refine ⟨n + n', Fin.append y y', Fin.append z z', ?_, ?_⟩
  · have e : p (θ x) = p (List.ofFn fun i => ⁅y i, z i⁆).prod * p x := by
      have e : p (θ x * x⁻¹ * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).2 hm
      rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at e
      exact mul_inv_eq_iff_eq_mul.1 e
    have e' : p (θ' x) = p (List.ofFn fun i => ⁅y' i, z' i⁆).prod * p x := by
      have e : p (θ' x * x⁻¹ * ((List.ofFn fun i => ⁅y' i, z' i⁆).prod)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).2 hm'
      rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at e
      exact mul_inv_eq_iff_eq_mul.1 e
    have hle : ∀ g ∈ L, p (θ' g) = 1 := fun g hg => (QuotientGroup.eq_one_iff _).2
      (Subgroup.lowerCentralSeries_mono 2 le_top <|
        (Subgroup.map_lowerCentralSeries (⊤ : Subgroup G) θ' 2).le (Subgroup.mem_map_of_mem θ' hg))
    have e'' : p (θ' (θ x)) = p (θ' (List.ofFn fun i => ⁅y i, z i⁆).prod) * p (θ' x) := by
      rw [← map_mul, ← map_mul]
      refine (mul_inv_eq_one.1 ?_)
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
      apply hle
      convert hm using 1
      group
    have es : p (θ' (List.ofFn fun i => ⁅y i, z i⁆).prod) =
        p (List.ofFn fun i => ⁅y i, z i⁆).prod := by
      rw [map_list_prod θ', map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
        List.map_ofFn]
      exact congrArg _ (congrArg List.ofFn (funext fun i => by
        simp only [Function.comp_apply, map_commutatorElement θ']; exact hcomm _ _))
    rw [← QuotientGroup.eq_one_iff]
    change p ((θ'.comp θ) x * x⁻¹ * _) = 1
    rw [map_mul, map_mul, map_inv, map_inv, MonoidHom.comp_apply, e'', es, e', ← mul_assoc,
      mul_inv_cancel_right, ← map_mul, mul_inv_eq_one]
    congr 1
    rw [← List.prod_append, ← List.ofFn_fin_append]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp))
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hs, hs', Submodule.coe_add, map_add]

end Laws

/-- The product of the classes of two loops is the class of the first followed by the second. -/
theorem op_fromPath_mul {X : Type*} [TopologicalSpace X] {x : X} (γ δ : Path x x) :
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) :=
  rfl

/-- Where the fundamental group is commutative and the intersection form zero, the trivial
homomorphism is the Johnson homomorphism. -/
theorem isJohnsonHomomorphism_one_of_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [PathConnectedSpace S]
    (o : Manifold.Orientation I S) (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
    (hcomm : ∀ p q : FundamentalGroup S x₀, p * q = q * p)
    (h0 : Manifold.IsHomologyIntersectionForm o (k := 1) (0 : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))) :
    IsJohnsonHomomorphism o x₀ hx₀ 1 := by
  refine ⟨0, h0, fun φ f hf x => ⟨0, Fin.elim0, Fin.elim0, ?_, by simp⟩⟩
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
    ULift.moduleEquiv (R := ℤ) (M := ℤ)
  let F : C(S, S) := ((f : S ≃ₜ S) : C(S, S))
  have hf' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom F)) = 𝟙 _ :=
    congrArg Iso.hom (show torelliGroup.action o (QuotientGroup.mk f : Mod o (∅ : Set S)) = 1 from
      hf ▸ φ.2)
  have key : ∀ {y : S} (h : F x₀ = y) (p : FundamentalGroup S x₀),
      Hurewicz.loopClass ψ y (Additive.ofMul (FundamentalGroup.mapOfEq F h p)) =
        Hurewicz.loopClass ψ x₀ (Additive.ofMul p) := by
    rintro y rfl p
    have := Hurewicz.loopClass_map ψ F x₀ (Additive.ofMul p)
    rw [hf'] at this
    refine Eq.trans ?_ this.symm
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg (fun u => Hurewicz.loopClass ψ (F x₀) (Additive.ofMul u))
      (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have hab := (Hurewicz.loopClass_eq_iff ψ x₀ _ _).1 (key (f.2.1.2 x₀ hx₀) x.unop)
  let : CommGroup (FundamentalGroup S x₀) := { mul_comm := hcomm }
  have hid := congrArg (Abelianization.lift (MonoidHom.id (FundamentalGroup S x₀))) hab
  simp only [Abelianization.lift_apply_of, MonoidHom.id_apply] at hid
  change MulOpposite.op (FundamentalGroup.mapOfEq F (f.2.1.2 x₀ hx₀) x.unop) * x⁻¹ * _ ∈ _
  rw [hid]
  simp [-Subgroup.lowerCentralSeries_succ]

/-- The annulus has a commutative fundamental group: it is a retract of `ℝ × S¹`. -/
theorem fundamentalGroup_annulus_comm (x : Manifold.Annulus.cyl.carrier)
    (p q : FundamentalGroup Manifold.Annulus.cyl.carrier x) : p * q = q * p :=
  FundamentalGroup.mul_comm_of_leftInverse
    (⟨fun p => (Multiplicative.ofAdd (p.1 : ℝ), p.2), by fun_prop⟩ :
      C(Manifold.Annulus.cyl.carrier, Multiplicative ℝ × Circle))
    (⟨fun p => (projIcc 0 1 zero_le_one p.1.toAdd, p.2), by fun_prop⟩ :
      C(Multiplicative ℝ × Circle, Manifold.Annulus.cyl.carrier))
    (fun z => Prod.ext (projIcc_val zero_le_one z.1) rfl)
    (fun p q => FundamentalGroup.mul_comm_of_isTopologicalGroup _ p q) p q

/-- **A surface with boundary**: on the annulus, whose first homology is not zero, the trivial
homomorphism is a Johnson homomorphism at every base point on the boundary, and there is one. -/
theorem annulus :
    (∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Manifold.Annulus.cyl.carrier), c ≠ 0) ∧
      ((𝓡∂ 2).boundary Manifold.Annulus.cyl.carrier).Nonempty ∧
      ∀ (x₀ : Manifold.Annulus.cyl.carrier) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary _),
        IsJohnsonHomomorphism Manifold.Annulus.cyl.orientation x₀ hx₀ 1 := by
  refine ⟨Manifold.Annulus.exists_ne_zero, ?_, fun x₀ hx₀ => ?_⟩
  · rw [Manifold.Annulus.boundary_eq_ends.1]
    exact ⟨Manifold.Annulus.cyl.outEnd (1 : Circle), Or.inr ⟨_, rfl⟩⟩
  · have : PathConnectedSpace Manifold.Annulus.cyl.carrier := by
      have : ContractibleSpace (Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
      have : LocallyPathConnectedSpace Circle :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
      have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
      exact inferInstanceAs (PathConnectedSpace (Icc (0 : ℝ) 1 × Circle))
    exact isJohnsonHomomorphism_one_of_comm _ x₀ hx₀ (fundamentalGroup_annulus_comm x₀)
      Manifold.Annulus.isHomologyIntersectionForm_zero

/-- **The link with the Johnson homomorphisms of automorphisms of the nilpotent quotients**: for
`σ` induced by `θ` on the quotient by the second term, the first Johnson homomorphism of `σ` at a
class is the product of commutators whose classes are the contraction of the value. -/
theorem isJohnsonHom_one_eq {g : ℕ} (S : OneBoundary g)
    {θ : FundamentalGroup S.carrier S.basepoint → FundamentalGroup S.carrier S.basepoint}
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2)}
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 1)}
    {Q : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {t : ⋀[ℤ]^3 ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hσ : ∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (θ x)) (hτ : S.IsJohnsonHom 1 σ τ)
    (ht : IsJohnsonValue (fun x : (FundamentalGroup S.carrier S.basepoint)ᵐᵒᵖ =>
      S.homologyClass x.unop) Q (fun x => MulOpposite.op (θ x.unop)) t)
    (x : FundamentalGroup S.carrier S.basepoint) :
    ∃ (n : ℕ) (y z : Fin n → (FundamentalGroup S.carrier S.basepoint)ᵐᵒᵖ),
      (τ (S.homologyClass x)).toMul.1 =
          QuotientGroup.mk (List.ofFn fun i => ⁅y i, z i⁆).prod.unop ∧
        ∑ i, ExteriorAlgebra.ι ℤ (S.homologyClass (y i).unop) *
            ExteriorAlgebra.ι ℤ (S.homologyClass (z i).unop) =
          CliffordAlgebra.contractLeft (Q.flip (S.homologyClass x))
            (t : ExteriorAlgebra ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) := by
  obtain ⟨n, y, z, hm, hs⟩ := ht (MulOpposite.op x)
  refine ⟨n, y, z, ?_, hs⟩
  set P := (List.ofFn fun i => ⁅y i, z i⁆).prod with hP
  have hP1 : P ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)ᵐᵒᵖ).lowerCentralSeries 1 :=
    list_prod_mem fun g hg => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let e := (MulEquiv.inv' (FundamentalGroup S.carrier S.basepoint)).symm.toMonoidHom
  have h1 := Subgroup.lowerCentralSeries_mono 1 le_top
    ((Subgroup.map_lowerCentralSeries _ e 1).le (Subgroup.mem_map_of_mem e hP1))
  have h2 := Subgroup.lowerCentralSeries_mono 2 le_top
    ((Subgroup.map_lowerCentralSeries _ e 2).le (Subgroup.mem_map_of_mem e hm))
  set L := (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2 with hL
  let p := QuotientGroup.mk' L
  have hc : Commute (p P.unop) (p x) :=
    commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement p _ x).symm.trans
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator
        (inv_mem_iff.1 h1) (Subgroup.mem_top x)))
  have h3 : p (x⁻¹ * θ x) = p P.unop := by
    have h4 : p (P.unop⁻¹ * (x⁻¹ * θ x)) = 1 := (QuotientGroup.eq_one_iff _).2 (inv_mem_iff.1 h2)
    rw [map_mul, map_inv, inv_mul_eq_one] at h4
    exact h4.symm
  have h5 : p (θ x) = (τ (S.homologyClass x)).toMul.1 * p x := (hσ x).symm.trans (hτ x)
  rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← map_mul] at h5
  rw [← h5, show θ x * x⁻¹ = x * (x⁻¹ * θ x) * x⁻¹ by group, map_mul, map_mul, h3, map_inv,
    ← hc.eq, mul_inv_cancel_right]
  rfl

/-- **Not in another dimension**: the interval has no Johnson homomorphism. -/
theorem not_isJohnsonHomomorphism_icc (x₀ : Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) (τ) :
    ¬ IsJohnsonHomomorphism (Manifold.Orientation.icc 0 1) x₀ hx₀ τ := by
  rintro ⟨Q, hQ, -⟩
  have := Manifold.HomologyIntersectionFormTest.finrank_eq hQ
  simp at this

section GenusTwo

/-- The generators `a₁`, `b₁`, `a₂`, `b₂` in genus two. -/
abbrev gen (x : Fin 2 ⊕ Fin 2) : FreeGroup (Fin 2 ⊕ Fin 2) := FreeGroup.of x

/-- The bounding pair map of the disjoint homologous curves `a₂` and `⁅a₁, b₁⁆ a₂`. -/
def boundingPairMap : FreeGroup (Fin 2 ⊕ Fin 2) →* FreeGroup (Fin 2 ⊕ Fin 2) :=
  let c := ⁅gen (.inl 0), gen (.inr 0)⁆ * gen (.inl 1)
  FreeGroup.lift (Sum.elim ![c * gen (.inl 0) * c⁻¹, c * gen (.inl 1) * c⁻¹]
    ![c * gen (.inr 0) * c⁻¹, gen (.inr 1) * ⁅gen (.inl 0), gen (.inr 0)⁆⁻¹])

/-- The twist along the separating curve `⁅a₁, b₁⁆`. -/
def separatingTwist : FreeGroup (Fin 2 ⊕ Fin 2) →* FreeGroup (Fin 2 ⊕ Fin 2) :=
  let ζ := ⁅gen (.inl 0), gen (.inr 0)⁆
  FreeGroup.lift (Sum.elim ![ζ * gen (.inl 0) * ζ⁻¹, gen (.inl 1)]
    ![ζ * gen (.inr 0) * ζ⁻¹, gen (.inr 1)])

/-- Both fix the boundary word, as maps of the surface fixed on the boundary do. -/
theorem fix_surfaceRelator :
    boundingPairMap (surfaceRelator 2) = surfaceRelator 2 ∧
      separatingTwist (surfaceRelator 2) = surfaceRelator 2 := by
  constructor <;>
    · simp [boundingPairMap, separatingTwist, surfaceRelator, gen, commutatorElement_def,
        List.ofFn_succ]
      group

variable {A : Type*} [AddCommGroup A] [Module ℤ A]
  {hF : FreeGroup (Fin 2 ⊕ Fin 2) →* Multiplicative A} (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ A)
  (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x) {Q : LinearMap.BilinForm ℤ A} {k : ℤ}
  (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))
  (hk : k * k = 1)

include hc hQ hk in
/-- **A bounding pair map has the value `k • (b₁ ∧ a₁ ∧ a₂)`**, `k` the sign of the form. -/
theorem isJohnsonValue_boundingPairMap :
    IsJohnsonValue (fun a => (hF a).toAdd) Q boundingPairMap
      (k • exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inl 1)]) := by
  refine isJohnsonValue_smul_of_generators c hc hQ hk fun y => ?_
  let L := (⊤ : Subgroup (FreeGroup (Fin 2 ⊕ Fin 2))).lowerCentralSeries 2
  let p := QuotientGroup.mk' L
  have hz : ∀ a b d, Commute (p ⁅a, b⁆) (p d) := fun a b d =>
    commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement p _ d).symm.trans
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
        (Subgroup.mem_top d)))
  have hcen : ∀ (a b : FreeGroup (Fin 2 ⊕ Fin 2)) (u : FreeGroup (Fin 2 ⊕ Fin 2) ⧸ L),
      Commute ⁅p a, p b⁆ u := fun a b u => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective L u
    rw [← map_commutatorElement]
    exact hz a b d
  have hcj : ∀ (a b : FreeGroup (Fin 2 ⊕ Fin 2)) (d x : FreeGroup (Fin 2 ⊕ Fin 2) ⧸ L),
      ⁅p a, p b⁆ * d * x * (d⁻¹ * ⁅p b, p a⁆) * x⁻¹ = ⁅d, x⁆ := fun a b d x => by
    rw [← commutatorElement_inv (p a) (p b), mul_assoc ⁅p a, p b⁆, mul_assoc ⁅p a, p b⁆,
      show d * x * (d⁻¹ * ⁅p a, p b⁆⁻¹) = d * x * d⁻¹ * ⁅p a, p b⁆⁻¹ by group,
      (hcen a b _).eq, inv_mul_cancel_right, commutatorElement_def]
  refine (QuotientGroup.eq_one_iff _).1 (show p _ = 1 from ?_)
  rw [map_mul, map_inv, mul_inv_eq_one]
  rcases y with i | i <;> fin_cases i <;>
    simp [boundingPairMap, gen, symplecticSum, Fin.sum_univ_two, hcj, commutatorElement_inv]
  · rw [(hcen _ _ _).eq, mul_assoc, mul_assoc, ← mul_assoc ⁅_, _⁆,
      ← commutatorElement_inv (p (gen (.inr 0))), inv_mul_cancel, one_mul, mul_inv_cancel]
  · rw [← (hcen _ _ _).eq, mul_inv_cancel_right]

/-- **Separating twists vanish.** -/
theorem isJohnsonValue_separatingTwist :
    IsJohnsonValue (fun a => (hF a).toAdd) Q separatingTwist 0 :=
  isJohnsonValue_zero_of_conj_commutator
    (ζ := ⁅gen (.inl 0), gen (.inr 0)⁆)
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) fun i => by
      rcases i with i | i <;> fin_cases i <;> simp [separatingTwist, gen]

include hc hQ hk in
/-- The value of the bounding pair map is not that of a separating twist. -/
theorem not_isJohnsonValue_boundingPairMap_zero :
    ¬ IsJohnsonValue (fun a => (hF a).toAdd) Q boundingPairMap 0 := by
  intro h
  have h0 := h.eq c hc hk hQ (isJohnsonValue_boundingPairMap c hc hQ hk)
  let φ : ⋀[ℤ]^3 A →ₗ[ℤ] ℤ := ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (c.coord (.inl 1)) ∘ₗ
      CliffordAlgebra.contractLeft (c.coord (.inl 0)) ∘ₗ
        CliffordAlgebra.contractLeft (c.coord (.inr 0)) ∘ₗ Submodule.subtype _
  have h1 : φ (exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inl 1)]) = 1 := by
    change ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord (.inl 1))
      (CliffordAlgebra.contractLeft (c.coord (.inl 0)) (CliffordAlgebra.contractLeft
        (c.coord (.inr 0)) (exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inl 1)] :
          ⋀[ℤ]^3 A).1))) = 1
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ι,
      CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
  have h2 := congrArg φ h0
  rw [map_zero, map_zsmul, h1, smul_eq_mul, mul_one] at h2
  simp [← h2] at hk

end GenusTwo

section Frame

/-- The first homology. -/
abbrev firstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {x₀ : S} {hx₀ : x₀ ∈ I.boundary S} {g : ℕ}
  (e : FreeGroup (Fin g ⊕ Fin g) ≃* (FundamentalGroup S x₀)ᵐᵒᵖ)
  {hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (firstHomology S)}
  (hFe : ∀ a, (hF a).toAdd = Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
    (Additive.ofMul (e a).unop))
  (c : Module.Basis (Fin g ⊕ Fin g) ℤ (firstHomology S))
  (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x) {k : ℤ} (hk : k * k = 1)
  (hform : ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q → ∀ x y,
    Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))

include hFe hc hk hform in
/-- **Uniqueness**: on such a surface there is at most one Johnson homomorphism. -/
theorem eq_of_frame {τ τ' : torelliGroup o →* Multiplicative
      (⋀[ℤ]^3 (firstHomology S))}
    (h : IsJohnsonHomomorphism o x₀ hx₀ τ) (h' : IsJohnsonHomomorphism o x₀ hx₀ τ') : τ = τ' := by
  obtain ⟨Q, hQ, hv⟩ := h
  obtain ⟨Q', hQ', hv'⟩ := h'
  have hQQ : Q = Q' := c.ext fun x => c.ext fun y => by rw [hform Q hQ, hform Q' hQ']
  subst hQQ
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
  have hi := fun t => isJohnsonValue_iff_of_mulEquiv e (t := t) (h := fun a => (hF a).toAdd)
    (θ := fun a => e.symm (MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (f.2.1.2 x₀ hx₀) (e a).unop)))
    (θ' := fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (f.2.1.2 x₀ hx₀) x.unop))
    (h' := fun x => Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
      (Additive.ofMul x.unop)) (Q := Q)
    (fun a => (hFe a).symm) (fun a => e.apply_symm_apply _)
  exact Multiplicative.toAdd.injective
    (((hi _).2 (hv φ f hf)).eq c hc hk (hform Q hQ) ((hi _).2 (hv' φ f hf)))

end Frame

section SurfaceOfType

/-- **The choice of the form is harmless**: it may be any intersection form. -/
theorem choice_of_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {x₀ : S}
    {hx₀ : x₀ ∈ I.boundary S} {τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S))}
    (h : IsJohnsonHomomorphism o x₀ hx₀ τ) {Q : LinearMap.BilinForm ℤ (firstHomology S)}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (φ : torelliGroup o)
    (f : diffeoGroup o (∅ : Set S)) (hf : (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ) :
    IsJohnsonValue (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
        Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q
      (fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
        (f.2.1.2 x₀ hx₀) x.unop))
      (Multiplicative.toAdd (τ φ)) :=
  (isJohnsonHomomorphism_iff_forall.1 h).2 Q hQ φ f hf

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ} (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0)
  {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)

include hS hx₀ in
/-- **The form is unique, and symplectic up to sign**: the hypothesis of the frame tests holds on
every surface with one boundary circle, in a frame in which the circle is the boundary word. -/
theorem form_unique_symplectic :
    ∃ (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
      (Q : LinearMap.BilinForm ℤ (firstHomology S)) (k : ℤ),
      Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
      (∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) ∧ k * k = 1 ∧
      ∀ x y, Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of x))))
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of y)))) =
          k * symplecticSum (Pi.single x 1) (Pi.single y 1) := by
  obtain ⟨γ, hγx, E, hγi, hrange, hE⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE
  exact ⟨E, Q, k, hQ, huniq, hk, hQv⟩

include hS in
/-- **Exactly one**, on every surface with one boundary circle. -/
theorem exists_unique : ∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ :=
  existsUnique_isJohnsonHomomorphism_of_isOfType hS hx₀

include hS in
/-- **The base point on the circle does not matter.** -/
theorem eq_of_basePoints {x₁ : S} (hx₁ : x₁ ∈ (𝓡∂ 2).boundary S)
    {τ τ' : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S))}
    (h : IsJohnsonHomomorphism o x₀ hx₀ τ) (h' : IsJohnsonHomomorphism o x₁ hx₁ τ') : τ = τ' :=
  isJohnsonHomomorphism_eq_of_boundary hS hx₀ hx₁ h h'

/-- **Such surfaces exist** in every genus, with their Johnson homomorphisms. -/
theorem every_genus (g : ℕ) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle) (x₀ : W.carrier)
      (hx₀ : x₀ ∈ (𝓡∂ 2).boundary W.carrier),
      IsOfType W.carrier g 1 0 ∧ ∃! τ, IsJohnsonHomomorphism W.orientation x₀ hx₀ τ :=
  exists_surface_with_johnsonHomomorphism g

omit [T2Space S] in
/-- **The sign follows the orientation**: the form of the opposite orientation is the negative
one, and with it the values are the negatives. -/
theorem value_neg_orientation {Q : LinearMap.BilinForm ℤ (firstHomology S)}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) {G : Type*} [Group G]
    (h : G → firstHomology S) (θ : G → G) (t : ⋀[ℤ]^3 (firstHomology S)) :
    Manifold.IsHomologyIntersectionForm (-o) (k := 1) (-Q) ∧
      (IsJohnsonValue h (-Q) θ t ↔ IsJohnsonValue h Q θ (-t)) := by
  refine ⟨Manifold.HomologyIntersectionFormTest.neg_orientation hQ, forall_congr' fun x => ?_⟩
  rw [show (-Q).flip (h x) = -(Q.flip (h x)) from LinearMap.ext fun a => rfl, map_neg,
    LinearMap.neg_apply, Submodule.coe_neg, map_neg]

end SurfaceOfType

section PointPushes

open FundamentalGroup (mapOfEq circleClass)
open FurtherTheory.JohnsonPush (loopCls)

/-- The classes of the generators of the marking `μ` are the basis `c`. -/
def IsClassBasis {S : Type} [TopologicalSpace S] {x₀ : S} {ι : Type}
    (μ : FundamentalGroup S x₀ ≃* FreeGroup ι) (c : Module.Basis ι ℤ (firstHomology S)) : Prop :=
  ∀ i, loopCls x₀ (Additive.ofMul (μ.symm (FreeGroup.of i))) = c i

/-- The form is `k` times the symplectic one in the basis `c`. -/
def IsSymplecticOn {A : Type} [AddCommGroup A] [Module ℤ A] {g : ℕ}
    (Q : LinearMap.BilinForm ℤ A) (c : Module.Basis (Fin g ⊕ Fin g) ℤ A) (k : ℤ) : Prop :=
  ∀ i j, Q (c i) (c j) = k * symplecticSum (Pi.single i 1) (Pi.single j 1)

/-- The element `a₁ ∧ b₁ + ⋯ + a_g ∧ b_g` of a basis. -/
abbrev canonicalElement {A : Type} [AddCommGroup A] [Module ℤ A] {g : ℕ}
    (c : Module.Basis (Fin g ⊕ Fin g) ℤ A) : ExteriorAlgebra ℤ A :=
  ∑ i, ExteriorAlgebra.ι ℤ (c (.inl i)) * ExteriorAlgebra.ι ℤ (c (.inr i))

/-- The circle `γ` is the boundary and `μ` reads it as the boundary word or its inverse. -/
def IsBoundaryMarking {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {g : ℕ} (γ : C(Circle, S))
    (μ : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g)) : Prop :=
  Function.Injective γ ∧ range γ = (𝓡∂ 2).boundary S ∧
    (μ (circleClass γ) = surfaceRelator g ∨ μ (circleClass γ) = (surfaceRelator g)⁻¹)

/-- The diffeomorphism acts on the loops at the base point as the push along `u`, modulo the normal
closure of the loop `ζ`. -/
def IsPushAlong {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : diffeoGroup o (∅ : Set S))
    (ζ u : FundamentalGroup S x₀) : Prop :=
  ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) w * (u * w * u⁻¹)⁻¹ ∈
    Subgroup.normalClosure {ζ}

/-- The diffeomorphism acts in the frame `e` as the bounding pair map of genus one. -/
def ActsAsPairMap {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* (FundamentalGroup S x₀)ᵐᵒᵖ)
    (f : diffeoGroup o (∅ : Set S)) : Prop :=
  ∀ a, e (FurtherTheory.Johnson.pairMap a) = MulOpposite.op (mapOfEq
    ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) (e a).unop)

section Values

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {g : ℕ}

/-- **The value of a point push**: where the classes of a marking, that reads a loop as the
boundary word, form a basis with the form `k = ± 1` times the symplectic one, a map acting as the
push along `u` modulo that loop has the value `k • [u] ∧ (a₁ ∧ b₁ + ⋯ + a_g ∧ b_g)`. -/
theorem push_value (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : Module.Basis (Fin g ⊕ Fin g) ℤ (firstHomology S)) (hc : IsClassBasis μ c)
    {ζ : FundamentalGroup S x₀} (hζ : μ ζ = surfaceRelator g)
    {Q : LinearMap.BilinForm ℤ (firstHomology S)}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) {k : ℤ} (hk : k * k = 1)
    (hQc : IsSymplecticOn Q c k) {τ} (h : IsJohnsonHomomorphism o x₀ hx₀ τ) {φ : torelliGroup o}
    {f : diffeoGroup o (∅ : Set S)} (hf : (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ)
    (u : FundamentalGroup S x₀) (hpush : IsPushAlong hx₀ f ζ u) :
    ((Multiplicative.toAdd (τ φ) : ⋀[ℤ]^3 (firstHomology S)) : ExteriorAlgebra ℤ _) =
      k • (ExteriorAlgebra.ι ℤ (loopCls x₀ (Additive.ofMul u)) * canonicalElement c) :=
  FurtherTheory.JohnsonPush.coe_eq_of_push_marking μ c hc hk hQc _ hζ u hpush
    ((isJohnsonHomomorphism_iff_forall.1 h).2 Q hQ φ f hf)

variable [T2Space S]

/-- **Equivariance**: a conjugate by a mapping class has the image of the value under the map
that the class induces on the first homology. -/
theorem value_conj (hS : IsOfType S g 1 0) {τ} (hτ : IsJohnsonHomomorphism o x₀ hx₀ τ)
    (h : diffeoGroup o (∅ : Set S)) {φ ψ : torelliGroup o}
    (hψ : (ψ : Mod o (∅ : Set S)) =
      (QuotientGroup.mk h : Mod o (∅ : Set S)) * (φ : Mod o (∅ : Set S)) * (QuotientGroup.mk h)⁻¹) :
    Multiplicative.toAdd (τ ψ) =
      exteriorPower.map 3 (torelliGroup.diffeoAction o h).hom.hom (Multiplicative.toAdd (τ φ)) := by
  have := hS.pathConnectedSpace
  obtain ⟨γ, hγx, E, hγi, hrange, hE⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨Q, hQ, -, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE
  obtain ⟨c, hc⟩ := FurtherTheory.JohnsonPush.exists_basis_loopCls E
  have hQc : ∀ i j, Q (c i) (c j) = k * symplecticSum (Pi.single i 1) (Pi.single j 1) :=
    fun i j => by rw [← hc, ← hc]; exact hQv i j
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
  have hf' : (QuotientGroup.mk (h * f * h⁻¹) : Mod o (∅ : Set S)) = ψ := by
    rw [hψ, ← hf]; rfl
  have hval := (isJohnsonHomomorphism_iff_forall.1 hτ).2 Q hQ
  refine FurtherTheory.JohnsonPush.eq_of_marking E c hc hk hQc _ (hval ψ _ hf') ?_
  let L : firstHomology S →ₗ[ℤ] firstHomology S := (torelliGroup.diffeoAction o h).hom.hom
  have hLQ : ∀ a b : firstHomology S, Q (L a) (L b) = 1 * Q a b := fun a b => by
    rw [one_mul]
    exact hQ.apply_map_diffeomorph hQ (⟨(h : S ≃ₜ S).toEquiv, contMDiff_of_mem_diffeoGroup h.2,
      contMDiff_symm_of_mem_diffeoGroup h.2⟩ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) h.2.1.1.2.2 a b
  have h1 := StableMappingClass.Johnson.isJohnsonValue_map L (k := 1) (by norm_num) hLQ
    (hval φ f hf)
  rw [one_smul] at h1
  let F : diffeoGroup o (∅ : Set S) → FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
    fun f => mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)
  have hFmul : ∀ f f', ∀ w, F (f * f') w = F f (F f' w) := fun f f' w =>
    (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((f' : S ≃ₜ S) : C(S, S))
      ((f : S ≃ₜ S) : C(S, S)) (f'.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * f').2.1.2 x₀ hx₀)) w).symm
  have hF1 : ∀ w, F 1 w = w := fun w => by
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
    simp only [F, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    rfl
  let eh : FundamentalGroup S x₀ ≃* FundamentalGroup S x₀ :=
    MonoidHom.toMulEquiv (F h) (F h⁻¹)
      (MonoidHom.ext fun w => by
        rw [MonoidHom.comp_apply, ← hFmul, inv_mul_cancel, hF1]; rfl)
      (MonoidHom.ext fun w => by
        rw [MonoidHom.comp_apply, ← hFmul, mul_inv_cancel, hF1]; rfl)
  refine (isJohnsonValue_iff_of_mulEquiv (MulEquiv.op eh) (fun y => ?_) fun y => ?_).1 h1
  · exact FurtherTheory.JohnsonPush.loopCls_mapOfEq ((h : S ≃ₜ S) : C(S, S)) (h.2.1.2 x₀ hx₀)
      y.unop
  · change MulOpposite.op (F h (F f y.unop)) =
      MulOpposite.op (F (h * f * h⁻¹) (F h y.unop))
    rw [hFmul, hFmul, ← hFmul h⁻¹ h, inv_mul_cancel, hF1]

/-- **Separating twists vanish**: for every split `h + k` of the genus some curve cuts off a piece
of type `(h, 1, 0)` from one of type `(k, 2, 0)`, and the twist about it is in the Torelli group
and has the value zero. -/
theorem separatingTwist_value {h k : ℕ} (hS : IsOfType S (h + k) 1 0) {τ}
    (hτ : IsJohnsonHomomorphism o x₀ hx₀ τ) :
    ∃ (C : Set S) (φ : torelliGroup o),
      (∃ A B : Set S, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = C ∧
        IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0) ∧
      IsDehnTwist o ∅ C (φ : Mod o (∅ : Set S)) ∧ τ φ = 1 := by
  have := hS.pathConnectedSpace
  obtain ⟨C, f, hC, htw, hdisp⟩ :=
    FurtherTheory.JohnsonSeparating.exists_separatingTwist_displacement_mem o hS hx₀
  let F := mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)
  have hmem : (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o := by
    refine FurtherTheory.JohnsonPush.mem_torelliGroup_of_loopCls_eq hx₀ f fun w => ?_
    have h1 := Abelianization.commutator_subset_ker (AddMonoidHom.toMultiplicativeRight
      (loopCls x₀)) (by
        rw [← Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.lowerCentralSeries_antitone _ one_le_two (hdisp w))
    have h2 : loopCls x₀ (Additive.ofMul (F w * w⁻¹)) = 0 := congrArg Multiplicative.toAdd h1
    rwa [ofMul_mul, map_add, ofMul_inv, map_neg, add_neg_eq_zero] at h2
  refine ⟨C, ⟨_, hmem⟩, hC, htw, Multiplicative.toAdd.injective ?_⟩
  obtain ⟨γ, hγx, E, hγi, hrange, hE⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨Q, hQ, -, j, hj, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE
  obtain ⟨c, hc⟩ := FurtherTheory.JohnsonPush.exists_basis_loopCls E
  refine FurtherTheory.JohnsonPush.eq_of_marking E c hc hj
    (fun a b => by rw [← hc, ← hc]; exact hQv a b) F
    ((isJohnsonHomomorphism_iff_forall.1 hτ).2 Q hQ ⟨_, hmem⟩ f rfl)
    (isJohnsonValue_zero_of_displacement_mem fun y => ?_)
  -- the same displacement read in the group of loops composed as paths
  have hy := Subgroup.lowerCentralSeries_mono 2 le_top ((Subgroup.map_lowerCentralSeries _
    (MulEquiv.inv' (FundamentalGroup S x₀)).toMonoidHom 2).le
      (Subgroup.mem_map_of_mem _ (hdisp y.unop⁻¹)))
  convert hy using 1
  refine MulOpposite.unop_injective ?_
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.inv'_apply, Function.comp_apply,
    MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_inv, map_inv, mul_inv_rev, inv_inv]
  rfl

/-- **A bounding pair map on every surface of genus two**: with the classes of a boundary frame a
basis in which the form is `k = ± 1` times the symplectic one, some element of the Torelli group
acts on the loops as the bounding pair map of genus one and has the value `k • (b₁ ∧ a₁ ∧ b₂)`,
which is not zero. -/
theorem boundingPair_value (hS : IsOfType S 2 1 0)
    {τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S))}
    (h : IsJohnsonHomomorphism o x₀ hx₀ τ) :
    ∃ (e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* (FundamentalGroup S x₀)ᵐᵒᵖ)
      (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (firstHomology S)) (k : ℤ) (φ : torelliGroup o)
      (f : diffeoGroup o (∅ : Set S)),
      k * k = 1 ∧ (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧
      Multiplicative.toAdd (τ φ) =
          k • exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inr 1)] ∧
      Multiplicative.toAdd (τ φ) ≠ 0 ∧ ActsAsPairMap hx₀ e f ∧
      (∀ Q : LinearMap.BilinForm ℤ (firstHomology S),
        Manifold.IsHomologyIntersectionForm o (k := 1) Q → IsSymplecticOn Q c k) ∧
      ∀ x, loopCls x₀ (Additive.ofMul (e (FreeGroup.of x)).unop) = c x := by
  obtain ⟨e, c, k, φ, f, hc, hk, hQ, hf, ha, hv⟩ :=
    FurtherTheory.Johnson.exists_genusTwo_frame_value o hS hx₀
  exact ⟨e, c, k, φ, f, hk, hf, (hv τ h).1, (hv τ h).2, ha, hQ, hc⟩

end Values

/-- **Point pushes in every genus**: there are surfaces with one boundary circle on which every
loop `u` is pushed by a map in the Torelli group, of value `[u] ∧ ω` with
`ω = a₁ ∧ b₁ + ⋯ + a_g ∧ b_g` in a symplectic basis, and on which a twist along the boundary
circle, a separating twist, is not trivial and has the value zero. -/
theorem exists_pushes (g : ℕ) (hg : 1 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (γ : C(Circle, S))
      (hγ : γ 1 ∈ (𝓡∂ 2).boundary S)
      (c : Module.Basis (Fin g ⊕ Fin g) ℤ (firstHomology S))
      (Q : LinearMap.BilinForm ℤ (firstHomology S))
      (τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S))),
      IsOfType S g 1 0 ∧ range γ = (𝓡∂ 2).boundary S ∧
        Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧ IsSymplecticOn Q c 1 ∧
        IsJohnsonHomomorphism o (γ 1) hγ τ ∧
        (∀ u, ∃ (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set S)),
          (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧ IsPushAlong hγ f (circleClass γ) u ∧
          ((Multiplicative.toAdd (τ φ) : ⋀[ℤ]^3 (firstHomology S)) : ExteriorAlgebra ℤ _) =
            ExteriorAlgebra.ι ℤ (loopCls (γ 1) (Additive.ofMul u)) * canonicalElement c) ∧
        ∃ φ : torelliGroup o, StableMappingClass.IsLeftBoundaryTwist o (φ : Mod o (∅ : Set S)) ∧
          φ ≠ 1 ∧ τ φ = 1 := by
  obtain ⟨S, _, _, _, _, o, γ, hγ, μ, hS, hγi, hr, hμ, hpush, ft, htw, hne, ht⟩ :=
    FurtherTheory.JohnsonPush.exists_push g hg
  have := hS.pathConnectedSpace
  obtain ⟨τ, hτ, -⟩ := existsUnique_isJohnsonHomomorphism_of_isOfType (o := o) hS hγ
  obtain ⟨Q, hQ, -, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hr rfl μ hμ
  obtain ⟨c, hc⟩ := FurtherTheory.JohnsonPush.exists_basis_loopCls μ
  have hQc : ∀ i j, Q (c i) (c j) = k * symplecticSum (Pi.single i 1) (Pi.single j 1) :=
    fun i j => by rw [← hc, ← hc]; exact hQv i j
  have hmem : ∀ (u : FundamentalGroup S (γ 1)) (f : diffeoGroup o (∅ : Set S)),
      (∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (u * w * u⁻¹)⁻¹ ∈
        Subgroup.normalClosure {circleClass γ}) →
      ∃ φ : torelliGroup o, (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧
        ((Multiplicative.toAdd (τ φ) : ⋀[ℤ]^3 (firstHomology S)) :
          ExteriorAlgebra ℤ (firstHomology S)) =
          k • (ExteriorAlgebra.ι ℤ (loopCls (γ 1) (Additive.ofMul u)) *
            ∑ i, ExteriorAlgebra.ι ℤ (c (.inl i)) * ExteriorAlgebra.ι ℤ (c (.inr i))) :=
    fun u f hu => ⟨⟨_, FurtherTheory.JohnsonPush.mem_torelliGroup_of_push hγ f
      (FurtherTheory.JohnsonPush.loopCls_eq_zero_of_relator μ hμ) hu⟩, rfl,
      push_value μ c hc hμ hQ hk hQc hτ (φ := ⟨_, _⟩) rfl u hu⟩
  -- normalise the sign of the form
  obtain ⟨b, hb, homega⟩ : ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ _,
      (∀ i j, Q (b i) (b j) = symplecticSum (Pi.single i 1) (Pi.single j 1)) ∧
        k • (∑ i, ExteriorAlgebra.ι ℤ (c (.inl i)) * ExteriorAlgebra.ι ℤ (c (.inr i))) =
          ∑ i, ExteriorAlgebra.ι ℤ (b (.inl i)) * ExteriorAlgebra.ι ℤ (b (.inr i)) := by
    classical
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with rfl | rfl
    · exact ⟨c, fun i j => by rw [hQc, one_mul], one_smul _ _⟩
    · refine ⟨c.reindex (Equiv.sumComm _ _), fun i j => ?_, ?_⟩
      · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hQc]
        rcases i with i | i <;> rcases j with j | j <;>
          simp [symplecticSum, Pi.single_apply] <;> split_ifs <;> simp
      · rw [neg_one_smul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          simpa using (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)).symm
  refine ⟨S, _, inferInstance, _, inferInstance, o, γ, hγ, b, Q, τ, hS, hr, hQ,
    fun i j => (hb i j).trans (one_mul _).symm, hτ,
    fun u => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hpush u
    obtain ⟨φ, hφ, hval⟩ := hmem u f hf
    exact ⟨φ, f, hφ, hf, by rw [hval, ← mul_smul_comm, homega]⟩
  · obtain ⟨φ, hφ, hval⟩ := hmem 1 ft ht
    refine ⟨φ, hφ ▸ htw, fun h1 => hne (by rw [hφ, h1]; rfl), ?_⟩
    rw [ofMul_one, map_zero, map_zero, zero_mul, smul_zero] at hval
    exact Multiplicative.toAdd.injective (Subtype.ext hval)

/-- **A value on a real surface of genus two**: in a symplectic basis read off a marking in which
the circle is the boundary word or its inverse, the push along `a₁` has the value `a₁ ∧ a₂ ∧ b₂`,
which is not zero. -/
theorem genus_two_value :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (γ : C(Circle, S))
      (hγ : γ 1 ∈ (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin 2 ⊕ Fin 2))
      (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (firstHomology S))
      (Q : LinearMap.BilinForm ℤ (firstHomology S))
      (τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomology S)))
      (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set S)),
      IsOfType S 2 1 0 ∧ IsBoundaryMarking γ μ ∧ IsClassBasis μ c ∧
        Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧ IsSymplecticOn Q c 1 ∧
        IsJohnsonHomomorphism o (γ 1) hγ τ ∧ (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧
        IsPushAlong hγ f (circleClass γ) (μ.symm (FreeGroup.of (.inl 0))) ∧
        Multiplicative.toAdd (τ φ) =
          exteriorPower.ιMulti ℤ 3 ![c (.inl 0), c (.inl 1), c (.inr 1)] ∧ τ φ ≠ 1 := by
  obtain ⟨S, _, _, _, _, o, γ, hγ, μ, hS, hγi, hr, hμ, hpush, -⟩ :=
    FurtherTheory.JohnsonPush.exists_push 2 (by norm_num)
  have := hS.pathConnectedSpace
  obtain ⟨τ, hτ, -⟩ := existsUnique_isJohnsonHomomorphism_of_isOfType (o := o) hS hγ
  obtain ⟨Q, hQ, -, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hr rfl μ hμ
  obtain ⟨c, hc⟩ := FurtherTheory.JohnsonPush.exists_basis_loopCls μ
  have hQc : ∀ i j, Q (c i) (c j) = k * symplecticSum (Pi.single i 1) (Pi.single j 1) :=
    fun i j => by rw [← hc, ← hc]; exact hQv i j
  -- where the form is minus the symplectic one read the circle backwards
  obtain ⟨μ', b, hμ', hb', hb, homega⟩ : ∃ (μ' : FundamentalGroup S (γ 1) ≃* _)
      (b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ _),
      (μ' (circleClass γ) = surfaceRelator 2 ∨ μ' (circleClass γ) = (surfaceRelator 2)⁻¹) ∧
        (∀ i, loopCls (γ 1) (Additive.ofMul (μ'.symm (FreeGroup.of i))) = b i) ∧
        (∀ i j, Q (b i) (b j) = symplecticSum (Pi.single i 1) (Pi.single j 1)) ∧
        k • (∑ i, ExteriorAlgebra.ι ℤ (c (.inl i)) * ExteriorAlgebra.ι ℤ (c (.inr i))) =
          ∑ i, ExteriorAlgebra.ι ℤ (b (.inl i)) * ExteriorAlgebra.ι ℤ (b (.inr i)) := by
    classical
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with rfl | rfl
    · exact ⟨μ, c, Or.inl hμ, hc, fun i j => by rw [hQc, one_mul], one_smul _ _⟩
    · let σ : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
        (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)
      refine ⟨μ.trans (FreeGroup.freeGroupCongr σ), c.reindex σ, Or.inr ?_, fun i => ?_,
        fun i j => ?_, ?_⟩
      · rw [MulEquiv.trans_apply, hμ]
        simp [surfaceRelator, List.ofFn_succ, σ, mul_assoc]
      · rw [Module.Basis.reindex_apply, ← hc]
        simp [MulEquiv.symm_trans_apply]
      · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hQc]
        revert i j
        simp only [σ]
        decide
      · simp [Fin.sum_univ_two, σ]
        rw [add_comm]
        congr 1 <;> exact (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)).symm
  obtain ⟨f, hf⟩ := hpush (μ'.symm (FreeGroup.of (.inl 0)))
  have hval : Multiplicative.toAdd (τ ⟨_, FurtherTheory.JohnsonPush.mem_torelliGroup_of_push hγ f
      (FurtherTheory.JohnsonPush.loopCls_eq_zero_of_relator μ hμ) hf⟩) =
      exteriorPower.ιMulti ℤ 3 ![b (.inl 0), b (.inl 1), b (.inr 1)] := by
    refine Subtype.ext ((push_value μ c hc hμ hQ hk hQc hτ (φ := ⟨_, _⟩) rfl _ hf).trans ?_)
    rw [← mul_smul_comm, homega, hb', exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ, Fin.sum_univ_two, mul_add, ← mul_assoc]
  refine ⟨S, _, inferInstance, _, inferInstance, o, γ, hγ, μ', b, Q, τ, _, f, hS, ⟨hγi, hr, hμ'⟩,
    hb', hQ, fun i j => (hb i j).trans (one_mul _).symm, hτ, rfl, hf, hval, fun h1 => ?_⟩
  have h := FurtherTheory.JohnsonPush.det_contractLeft_wedge b (b.coord (.inr 1))
  rw [← hval, h1, toAdd_one, ZeroMemClass.coe_zero, map_zero, map_zero] at h
  simp [Module.Basis.coord_apply] at h

/-- **The form is not a free choice of sign**: on a surface of genus two the pointwise inverse of
the Johnson homomorphism, which the negative form gives, is not one. -/
theorem genus_two_not_inverse :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
      (τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3
        (firstHomology S))),
      IsOfType S 2 1 0 ∧ IsJohnsonHomomorphism o x₀ hx₀ τ ∧
        ¬ IsJohnsonHomomorphism o x₀ hx₀ τ⁻¹ := by
  obtain ⟨S, _, _, _, _, o, γ, hγ, μ, c, Q, τ, φ, f, hS, -, -, -, -, hτ, -, -, hval, -⟩ :=
    genus_two_value
  refine ⟨S, _, inferInstance, _, inferInstance, o, _, hγ, τ, hS, hτ, fun h => ?_⟩
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun
    ((existsUnique_isJohnsonHomomorphism_of_isOfType hS hγ).unique h hτ) φ)
  rw [MonoidHom.inv_apply, toAdd_inv, hval] at h1
  have h2 := FurtherTheory.JohnsonPush.det_contractLeft_wedge c (c.coord (.inr 1))
  have h3 := congrArg (fun t : ⋀[ℤ]^3 _ => FurtherTheory.JohnsonPush.det (c.coord (.inl 0))
    (c.coord (.inl 1)) (CliffordAlgebra.contractLeft (c.coord (.inr 1))
      (t : ExteriorAlgebra ℤ _))) h1
  simp only [Submodule.coe_neg, map_neg, h2] at h3
  simp [Module.Basis.coord_apply] at h3

end PointPushes

end Surface.JohnsonHomomorphismSanity

end
