import Canon.Skein.Cluster.FockGoncharov.ModularGroup
import Mathlib.CategoryTheory.Groupoid.Discrete

noncomputable section

open CategoryTheory

namespace ClusterEnsemble.LatticeSeed.Sanity

/-- The rank-one seed: `Λ = ℤ`, `e = 1`, `I₀ = ∅`, `d = 1`, zero form. -/
abbrev rankOne : LatticeSeed Unit (Unit → ℤ) where
  basis := Pi.basisFun ℤ Unit
  frozen := ∅
  d := fun _ => 1
  d_pos := fun _ => one_pos
  gcd_d := fun _ => by simp
  form := 0
  form_skew := fun _ _ => by simp
  integral := fun _ _ _ => ⟨0, by simp⟩

theorem hk : () ∉ rankOne.frozen := fun h => h

/-- `μ(i)` for the rank-one seed. -/
abbrev tMut : LatticeSeed Unit (Unit → ℤ) := rankOne.mutate () hk

theorem hkT : () ∉ tMut.frozen := fun h => h

/-- `μμ(i)` for the rank-one seed. -/
abbrev uMut : LatticeSeed Unit (Unit → ℤ) := tMut.mutate () hkT

/-- The isomorphism `σ = 1` between two rank-one seeds with zero forms, the same `I₀` and `d`. -/
def idIso (v w : LatticeSeed Unit (Unit → ℤ)) (hf : w.frozen = v.frozen) (hd : w.d = v.d)
    (hv : v.form = 0) (hw : w.form = 0) : v.Iso w where
  σ := 1
  frozen_iff _ := by rw [hf]
  d_eq _ := by rw [hd]
  form_eq _ _ := by rw [hv, hw]; rfl

/-- `μ` followed by the isomorphism `σ = 1` back to `i`. -/
def cMut : rankOne.ClusterTransformation rankOne :=
  (Quiver.Path.nil.cons (ClusterStep.mutate () hk : rankOne ⟶ tMut)).cons
    (ClusterStep.iso (idIso tMut rankOne rfl rfl rfl rfl) : tMut ⟶ rankOne)

/-- `μ μ : i → μμ(i)`. -/
def cMutMut : rankOne.ClusterTransformation uMut :=
  (Quiver.Path.nil.cons (ClusterStep.mutate () hk : rankOne ⟶ tMut)).cons
    (ClusterStep.mutate (s := tMut) () hkT : tMut ⟶ uMut)

/-- The isomorphism `σ = 1 : μμ(i) → i`. -/
def eUS : uMut ⟶ rankOne := ClusterStep.iso (idIso uMut rankOne rfl rfl rfl rfl)

/-- The isomorphism `σ = 1 : i → μμ(i)`. -/
def eSU : rankOne ⟶ uMut := ClusterStep.iso (idIso rankOne uMut rfl rfl rfl rfl)

/-- The isomorphism `σ = 1 : i → i`. -/
def eSS : rankOne ⟶ rankOne := ClusterStep.iso (idIso rankOne rankOne rfl rfl rfl rfl)

/-- `μ μ` followed by the isomorphism `σ = 1` back to `i`. -/
def cMutMutIso : rankOne.ClusterTransformation rankOne := cMutMut.cons eUS

/-- The `ℚ`-point `X = q` of the rank-one seed X-torus. -/
abbrev xPt (q : ℚˣ) : (Unit → ℤ) →+ Additive ℚˣ :=
  (rankOne.basis.constr ℤ fun _ => Additive.ofMul q).toAddMonoidHom

/-- The class in `Ĝ` of a transformation between rank-one seeds. -/
abbrev toSpecial {v w : LatticeSeed Unit (Unit → ℤ)} (c : v.ClusterTransformation w) :=
  (CategoryTheory.Quotient.functor (SpecialHomRel (I := Unit) (Λ := Unit → ℤ))).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

/-- The point `xPt q` has coordinate `X = q`. -/
theorem xPt_basis (q : ℚˣ) : xPt q (rankOne.basis ()) = Additive.ofMul q :=
  Module.Basis.constr_basis (b := rankOne.basis) (S := ℤ) (fun _ => Additive.ofMul q) ()

/-- `μ_k^* X'_k = X_k⁻¹`, evaluated on the basis vector `e'_k`. -/
theorem xMutation_basis_self {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) :
    s.xMutation k hk x hx ((s.mutate k hk).basis k) = Additive.ofMul (x (s.basis k)).toMul⁻¹ := by
  simp [xMutation]

/-- `μ_k^* A'_k = A_k⁻¹ (A_k⁺ + A_k⁻)`, evaluated on the quasidual vector `f'_k`. -/
theorem aMutation_basis_self {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis k) =
      Additive.ofMul ((a (s.quasidualBasis k)).toMul⁻¹ * ha.unit) := by
  simp [aMutation]

/-- A rank-one seed with zero form has `ε_kk = 0`. -/
theorem exchangeExponent_eq_zero (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0)
    (h : () ∉ v.frozen) (i : Unit) : v.toSeed.exchangeExponent () (Seed.integral_row h) i = 0 := by
  have := v.toSeed.exchangeExponent_cast () (Seed.integral_row h) i
  rw [show v.toSeed.ε () i = 0 by simp [LatticeSeed.toSeed, hv]] at this
  exact_mod_cast this

/-- A rank-one seed with zero form has `A_k⁺ = 1`. -/
theorem aPlus_eq_one (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0) (h : () ∉ v.frozen)
    {M : Type*} [CommMonoid M] (A : Unit → M) : v.toSeed.aPlus () (Seed.integral_row h) A = 1 := by
  simp [Seed.aPlus, exchangeExponent_eq_zero v hv h]

/-- A rank-one seed with zero form has `A_k⁻ = 1`. -/
theorem aMinus_eq_one (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0) (h : () ∉ v.frozen)
    {M : Type*} [CommMonoid M] (A : Unit → M) : v.toSeed.aMinus () (Seed.integral_row h) A = 1 := by
  simp [Seed.aMinus, exchangeExponent_eq_zero v hv h]

/-- `(a⁻¹ u)⁻¹ u = a` in a commutative group. -/
theorem inv_mul_inv_mul {G : Type*} [CommGroup G] (a u : G) : (a⁻¹ * u)⁻¹ * u = a := by
  rw [mul_inv_rev, inv_inv, mul_comm u⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]

/-- `μ_k ∘ μ_k` (closed up by the isomorphism `σ = 1`) is a trivial cluster
transformation, on the rank-one seed. -/
theorem isTrivial_mutate_mutate : cMutMutIso.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · simp only [cMutMutIso, cMutMut, eUS, ClusterTransformation.toriMap, Option.bind,
      ClusterStep.xMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.xMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.xMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine rankOne.basis.ext fun i => ?_
    obtain ⟨⟩ := i
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      xMutation_basis_self, toMul_ofMul, inv_inv, ofMul_toMul]
  · simp only [cMutMutIso, cMutMut, eUS, ClusterTransformation.toriMap, Option.bind,
      ClusterStep.aMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.aMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.aMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine rankOne.quasidualBasis.ext fun i => ?_
    obtain ⟨⟩ := i
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      aMutation_basis_self, toMul_ofMul]
    have key : ∀ u : Kˣ, (u : K) = (h1.unit : K) →
        ((a (rankOne.quasidualBasis ())).toMul⁻¹ * h1.unit)⁻¹ * u =
          (a (rankOne.quasidualBasis ())).toMul :=
      fun u hu => by rw [Units.ext hu, inv_mul_inv_mul]
    refine (congrArg Additive.ofMul (key _ ?_)).trans (ofMul_toMul _)
    rw [IsUnit.unit_spec, IsUnit.unit_spec, aPlus_eq_one tMut rfl hk, aMinus_eq_one tMut rfl hk,
      aPlus_eq_one rankOne rfl hk, aMinus_eq_one rankOne rfl hk]

/-- The X-map of `μ` followed by the isomorphism `σ = 1` is `X ↦ X⁻¹` (where defined). -/
theorem xMap_mutate_relabel (q : ℚˣ) (hq : IsUnit (1 + (q : ℚ))) :
    (cMut.toriMap ℚ).1 (xPt q) = some (xPt q⁻¹) := by
  have hx : IsUnit (1 + ((xPt q (rankOne.basis ())).toMul : ℚ)) := by
    rw [xPt_basis, toMul_ofMul]; exact hq
  simp only [cMut, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap]
  split_ifs with h1
  · simp only [ClusterStep.xMap, Option.some.injEq]
    apply AddMonoidHom.toIntLinearMap_injective
    refine rankOne.basis.ext fun i => ?_
    obtain ⟨⟩ := i
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      xMutation_basis_self, Module.Basis.constr_basis, toMul_ofMul]
  all_goals exact absurd hx h1

/-- Non-instance: a single mutation closed up by the isomorphism `σ = 1` is not trivial (it sends
`X = 2` to `X = 1/2` over `ℚ`). -/
theorem not_isTrivial_mutate_relabel : ¬ cMut.IsTrivial := by
  intro h
  have h2 : IsUnit (1 + ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ)) :=
    isUnit_iff_ne_zero.2 (by norm_num)
  have := congrArg (fun y : (Unit → ℤ) →+ Additive ℚˣ => (y (rankOne.basis ())).toMul)
    ((h ℚ).1 _ _ (xMap_mutate_relabel _ h2))
  norm_num [Units.ext_iff] at this

/-- Characterisation: the class in `Γ_i` of the trivial loop `μμ` (closed up by `σ = 1`) is `1`. -/
theorem toModular_mutate_mutate :
    (CategoryTheory.Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath cMutMutIso)) = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ isTrivial_mutate_mutate)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- Characterisation: in `Ĝ`, the loop `μμ` closed up by `σ = 1` is the identity, by the special
relations `μ_k μ_k = σ`, `σ τ = τσ`, `1 = 𝟙`. -/
theorem toSpecial_mutate_mutate : toSpecial cMutMutIso = 𝟙 _ := by
  have h1 : toSpecial cMutMut = toSpecial (Quiver.Path.nil.cons eSU) :=
    CategoryTheory.Quotient.sound _ (SpecialHomRel.of _ _ (.mutate_mutate ()))
  have h2 : toSpecial ((Quiver.Path.nil.cons eSU).cons eUS) =
      toSpecial (Quiver.Path.nil.cons eSS) :=
    CategoryTheory.Quotient.sound _ (SpecialHomRel.of _ _ (.relabel_relabel 1 1))
  have h3 : toSpecial (Quiver.Path.nil.cons eSS) = toSpecial Quiver.Path.nil :=
    CategoryTheory.Quotient.sound _ (SpecialHomRel.of _ _ .relabel_one)
  have hc : ∀ {v w x : LatticeSeed Unit (Unit → ℤ)} (c : v.ClusterTransformation w) (e : w ⟶ x),
      toSpecial (c.cons e) = toSpecial c ≫ toSpecial (Quiver.Path.nil.cons e) := by
    intro v w x c e
    simp only [toSpecial, Prefunctor.mapPath_cons, Prefunctor.mapPath_nil, composePath_cons,
      composePath_nil, Category.id_comp, CategoryTheory.Functor.map_comp]
  rw [cMutMutIso, hc, h1, ← hc, h2, h3]
  simp only [toSpecial, Prefunctor.mapPath_nil, composePath_nil, CategoryTheory.Functor.map_id]

/-- Seeds of rank zero (`I = ∅`, `Λ = 0`): there is only one. -/
instance : Subsingleton (LatticeSeed Empty (Empty → ℤ)) := ⟨fun a b => by
  obtain ⟨b1, f1, d1, _, _, F1, _, _⟩ := a
  obtain ⟨b2, f2, d2, _, _, F2, _, _⟩ := b
  obtain rfl : b1 = b2 := Module.Basis.eq_of_apply_eq fun i => i.elim
  obtain rfl : f1 = f2 := Set.ext fun i => i.elim
  obtain rfl : d1 = d2 := funext fun i => i.elim
  obtain rfl : F1 = F2 := LinearMap.ext fun x => LinearMap.ext fun y => by
    simp only [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rfl⟩

/-- Over a single vertex, if every loop arrow becomes `𝟙` in a quotient of the free groupoid,
every automorphism there is `𝟙`. -/
theorem aut_subsingleton {V : Type} [Quiver V] [Subsingleton V]
    {r : HomRel (Quiver.FreeGroupoid V)}
    (h : ∀ (v : V) (f : v ⟶ v),
      (CategoryTheory.Quotient.functor r).map ((Quiver.FreeGroupoid.of V).map f) = 𝟙 _)
    (v₀ : V) : Subsingleton (Aut (⟨⟨v₀⟩⟩ : CategoryTheory.Quotient r)) := by
  have hpre : Quiver.FreeGroupoid.of V ⋙q
      ((Functor.const (Quiver.FreeGroupoid V)).obj
        (⟨⟨v₀⟩⟩ : CategoryTheory.Quotient r)).toPrefunctor
      = Quiver.FreeGroupoid.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor := by
    refine Prefunctor.ext (fun v => ?_) (fun v w f => ?_)
    · obtain rfl := Subsingleton.elim v v₀; rfl
    · have hv := Subsingleton.elim v v₀
      have hw := Subsingleton.elim w v₀
      subst hv hw
      exact (h _ f).symm
  have hΦ := (Quiver.FreeGroupoid.lift_unique _ (CategoryTheory.Quotient.functor r) rfl).trans
    (Quiver.FreeGroupoid.lift_unique _ _ hpre).symm
  suffices key : ∀ f : Aut (⟨⟨v₀⟩⟩ : CategoryTheory.Quotient r), f = 1 from
    ⟨fun f g => (key f).trans (key g).symm⟩
  intro f
  obtain ⟨p, hp⟩ := Quot.exists_rep f.hom
  apply Iso.ext
  show f.hom = 𝟙 _
  rw [← hp]
  show (CategoryTheory.Quotient.functor r).map p = 𝟙 _
  rw [CategoryTheory.Functor.congr_hom hΦ p]
  simp
  rfl

/-- Every loop at a rank-zero seed is trivial (both tori are points). -/
theorem rankZero_isTrivial (v : LatticeSeed Empty (Empty → ℤ))
    (c : v.ClusterTransformation v) : c.IsTrivial := fun K _ =>
  ⟨fun x y _ => AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero],
    fun a b _ => AddMonoidHom.ext fun z => by
      have hz : z = 0 := Subtype.ext <| LinearMap.ext fun w => by
        simp [Subsingleton.elim w 0]
      rw [hz, map_zero, map_zero]⟩

/-- Degenerate case: for a rank-zero seed the cluster modular group is trivial. -/
theorem rankZero_clusterModularGroup_subsingleton (s : LatticeSeed Empty (Empty → ℤ)) :
    Subsingleton s.ClusterModularGroup :=
  aut_subsingleton (fun v f => by
    have := CategoryTheory.Quotient.sound _ (TrivialHomRel.of f.toPath (rankZero_isTrivial v _))
    simpa only [Prefunctor.mapPath_toPath, composePath_toPath,
      CategoryTheory.Functor.map_id] using this) s

/-- Degenerate case: for a rank-zero seed the special cluster modular group is trivial. -/
theorem rankZero_specialClusterModularGroup_subsingleton (s : LatticeSeed Empty (Empty → ℤ)) :
    Subsingleton s.SpecialClusterModularGroup :=
  aut_subsingleton (fun v f => by
    have hw : SpecialRelation v (ClusterTransformation.word f.toPath)
        (ClusterTransformation.word (Quiver.Path.nil : Quiver.Path v v)) := by
      show SpecialRelation v ([] ++ [ClusterStep.label (s := v) f]) []
      cases hl : ClusterStep.label (s := v) f with
      | inl k => exact k.elim
      | inr σ => rw [show σ = 1 from Equiv.ext fun i => i.elim]; exact .relabel_one
    have := CategoryTheory.Quotient.sound _ (SpecialHomRel.of _ _ hw)
    simpa only [Prefunctor.mapPath_toPath, composePath_toPath, Prefunctor.mapPath_nil,
      composePath_nil, CategoryTheory.Functor.map_id] using this) s

/-- The `A₂` seed: `I = {1, 2}`, `I₀ = ∅`, `ε = [[0,1],[-1,0]]`, `d = (1, 1)`. -/
def a2Seed : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := by fin_cases i <;> fin_cases j <;> simp <;> exact ⟨_, rfl⟩
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of `A₂` on `ℤ²`. -/
abbrev a2 : LatticeSeed (Fin 2) (Fin 2 → ℤ) := a2Seed.toLatticeSeed

theorem a2_hk : (0 : Fin 2) ∉ a2.frozen := fun h => h

/-- On the `A₂` lattice seed `(e_a, e_b) = ε_ab`. -/
theorem a2_form (a b : Fin 2) :
    a2.form (a2.basis a) (a2.basis b) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [a2Seed, Seed.toLatticeSeed, Fin.sum_univ_two]

/-- The seed isomorphism `σ = (1 2) : μ₁(A₂) → A₂`: `μ₁` negates `e₁` and fixes `e₂`, so
`(e'₁, e'₂)' = -1 = (e₂, e₁)`; `σ_12 ∘ μ_1` is the generator of the pentagon relation
(FG, Cluster ensembles, §1.2 and Proposition 1.8). -/
def a2MutSwap : (a2.mutate 0 a2_hk).Iso a2 where
  σ := Equiv.swap 0 1
  frozen_iff _ := Iff.rfl
  d_eq a := by fin_cases a <;> rfl
  form_eq a b := by
    have he : a2.toSeed.ε 1 0 = -1 := by
      simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]
    have hf : max ⌊(-1 : ℚ)⌋ 0 = 0 := by norm_num
    fin_cases a <;> fin_cases b <;> simp [mutate, a2_form, he, hf]

/-- The sign `±1` of an elementary transformation of rank-one seeds: `1` for a mutation (whose
X-map is the identity of `Hom(Λ, Kˣ)`) and `det φ⁻¹` for a seed isomorphism `φ`. -/
def stepSign : {v w : LatticeSeed Unit (Unit → ℤ)} → v.ClusterStep w → ℤˣ
  | _, _, .mutate _ _ => 1
  | v, w, .iso e => LinearEquiv.det (w.basis.equiv v.basis e.σ.symm)

/-- The sign of a transformation of rank-one seeds: the product of the signs of its steps. -/
def pathSign {v : LatticeSeed Unit (Unit → ℤ)} :
    {w : LatticeSeed Unit (Unit → ℤ)} → v.ClusterTransformation w → ℤˣ
  | _, .nil => 1
  | _, .cons c e => pathSign c * stepSign e

/-- In rank one a linear automorphism of `ℤ` is multiplication by its determinant. -/
theorem linearEquiv_apply_eq_det_smul (ψ : (Unit → ℤ) ≃ₗ[ℤ] (Unit → ℤ)) (v : Unit → ℤ) :
    ψ v = ((LinearEquiv.det ψ : ℤˣ) : ℤ) • v := by
  have hd : ((LinearEquiv.det ψ : ℤˣ) : ℤ) = ψ (fun _ => 1) () := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun ℤ Unit), Matrix.det_unique]
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.coe_coe]
    rw [show (Pi.single () 1 : Unit → ℤ) = fun _ => 1 from funext fun _ => by simp]
  have hv : v = v () • (fun _ => (1 : ℤ)) := funext fun _ => by simp
  rw [hd, hv, map_zsmul]
  funext u; simp [mul_comm]

/-- A `ℚ`-point of a rank-one X-torus is `w ↦ x(e)^{w()}`. -/
theorem xPoint_apply (x : (Unit → ℤ) →+ Additive ℚˣ) (w : Unit → ℤ) :
    x w = w () • x (fun _ => 1) := by
  conv_lhs => rw [show w = w () • (fun _ => (1 : ℤ)) from funext fun _ => by simp]
  exact map_zsmul x _ _

/-- A `ℚ`-point of a rank-one X-torus with `x(e) > 0` is positive on every vector. -/
theorem xPoint_pos (x : (Unit → ℤ) →+ Additive ℚˣ) (hx : 0 < ((x (fun _ => 1)).toMul : ℚ))
    (w : Unit → ℤ) : 0 < ((x w).toMul : ℚ) := by
  rw [xPoint_apply, toMul_zsmul, Units.val_zpow_eq_zpow_val]
  exact zpow_pos hx _

/-- In rank one the X-map of a transformation `c` is `x ↦ x^{sign c}`, and it is defined at every
`ℚ`-point with `x(e) > 0`. -/
theorem toriMap_fst_eq {v w : LatticeSeed Unit (Unit → ℤ)} (c : v.ClusterTransformation w)
    (x : (Unit → ℤ) →+ Additive ℚˣ) (hx : 0 < ((x (fun _ => 1)).toMul : ℚ)) :
    (c.toriMap ℚ).1 x = some (((pathSign c : ℤˣ) : ℤ) • x) := by
  induction c with
  | nil => simp [ClusterTransformation.toriMap, pathSign]
  | @cons u u' c e ih =>
    simp only [ClusterTransformation.toriMap, ih, Option.bind_some]
    set y := ((pathSign c : ℤˣ) : ℤ) • x with hy
    have hy0 : 0 < ((y (fun _ => 1)).toMul : ℚ) := by
      rw [hy, AddMonoidHom.smul_apply, toMul_zsmul, Units.val_zpow_eq_zpow_val]
      exact zpow_pos hx _
    cases e with
    | mutate k hk =>
      obtain ⟨⟩ := k
      have hu : IsUnit (1 + ((y (u.basis ())).toMul : ℚ)) :=
        isUnit_iff_ne_zero.2 (by linarith [xPoint_pos y hy0 (u.basis ())])
      simp only [ClusterStep.xMap, dif_pos hu, pathSign, stepSign, mul_one, Option.some.injEq]
      apply AddMonoidHom.toIntLinearMap_injective
      refine (u.mutate () hk).basis.ext fun i => ?_
      obtain ⟨⟩ := i
      simp only [AddMonoidHom.coe_toIntLinearMap, xMutation_basis_self]
      simp only [mutate, Module.Basis.map_apply, mutationAut_basis, if_pos, map_neg]
      rw [hy, AddMonoidHom.smul_apply]
      rfl
    | iso e =>
      simp only [ClusterStep.xMap, pathSign, stepSign, Option.some.injEq]
      ext w
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
        linearEquiv_apply_eq_det_smul, map_zsmul, hy, AddMonoidHom.smul_apply, Units.val_mul,
        mul_smul]
      rw [smul_comm]

/-- The sign of a trivial loop of rank-one seeds is `1`. -/
theorem pathSign_eq_one_of_isTrivial {v : LatticeSeed Unit (Unit → ℤ)}
    (c : v.ClusterTransformation v) (h : c.IsTrivial) : pathSign c = 1 := by
  let x : (Unit → ℤ) →+ Additive ℚˣ := ((Pi.basisFun ℤ Unit).constr ℤ fun _ =>
    Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero)).toAddMonoidHom
  have hx1 : x (fun _ => 1) = Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) := by
    rw [show (fun _ => (1 : ℤ)) = Pi.basisFun ℤ Unit () from funext fun _ => by simp]
    exact Module.Basis.constr_basis (b := Pi.basisFun ℤ Unit) (S := ℤ) _ ()
  have hx : 0 < ((x (fun _ => 1)).toMul : ℚ) := by rw [hx1]; norm_num
  have := congrArg (fun y : (Unit → ℤ) →+ Additive ℚˣ => ((y (fun _ => 1)).toMul : ℚ))
    ((h ℚ).1 _ _ (toriMap_fst_eq c x hx))
  rcases Int.units_eq_one_or (pathSign c) with h1 | h1
  · exact h1
  · simp only [h1, AddMonoidHom.smul_apply, toMul_zsmul, hx1, Units.val_neg, Units.val_one] at this
    norm_num at this

/-- The sign of elementary transformations as a prefunctor to the one-object groupoid `ℤˣ`. -/
def signPrefunctor : LatticeSeed Unit (Unit → ℤ) ⥤q SingleObj ℤˣ where
  obj _ := SingleObj.star _
  map e := stepSign e

/-- The sign of a path, composed in the free groupoid and mapped by the lift of `signPrefunctor`. -/
theorem lift_map_composePath {v w : LatticeSeed Unit (Unit → ℤ)} (c : v.ClusterTransformation w) :
    (Quiver.FreeGroupoid.lift signPrefunctor).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) = (pathSign c : ℤˣ) := by
  induction c with
  | nil => exact (Quiver.FreeGroupoid.lift signPrefunctor).map_id _
  | cons c e ih =>
    rw [Prefunctor.mapPath_cons, composePath_cons, Functor.map_comp, ih, SingleObj.comp_as_mul]
    have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec signPrefunctor) e
    rw [Quiver.homOfEq_rfl] at h
    rw [show (Quiver.FreeGroupoid.lift signPrefunctor).map ((Quiver.FreeGroupoid.of _).map e) =
      signPrefunctor.map e from h]
    exact mul_comm (stepSign e) (pathSign c)

/-- The sign functor `G → ℤˣ` on rank-one seeds: trivial loops have sign `1`. -/
def signFunctor : ClusterModularGroupoid Unit (Unit → ℤ) ⥤ SingleObj ℤˣ :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift signPrefunctor) (by
    rintro _ _ _ _ ⟨c, h⟩
    rw [lift_map_composePath, pathSign_eq_one_of_isTrivial c h]
    exact ((Quiver.FreeGroupoid.lift signPrefunctor).map_id _).symm)

/-- Non-degeneracy: the rank-one cluster modular group is non-trivial; the class of `μ` closed up
by `σ = 1` has sign `−1`. -/
theorem nontrivial_rankOne : Nontrivial rankOne.ClusterModularGroup := by
  let g : (⟨⟨rankOne⟩⟩ : ClusterModularGroupoid Unit (Unit → ℤ)) ⟶ ⟨⟨rankOne⟩⟩ :=
    (CategoryTheory.Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath cMut))
  refine ⟨⟨(Groupoid.isoEquivHom _ _).symm g, 1, fun hg => ?_⟩⟩
  have hg' : g = 𝟙 _ := congrArg Iso.hom hg
  have hs : pathSign cMut = 1 := by
    have := congrArg signFunctor.map hg'
    rw [signFunctor.map_id] at this
    exact (lift_map_composePath cMut).symm.trans this
  have h2 : IsUnit (1 + ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ)) :=
    isUnit_iff_ne_zero.2 (by norm_num)
  have he : (fun _ => (1 : ℤ)) = rankOne.basis () := funext fun _ => by simp
  have := (toriMap_fst_eq cMut (xPt _) (by rw [he, xPt_basis]; norm_num)).symm.trans
    (xMap_mutate_relabel _ h2)
  rw [hs, Units.val_one, one_smul, Option.some.injEq] at this
  have := congrArg (fun y : (Unit → ℤ) →+ Additive ℚˣ => ((y (rankOne.basis ())).toMul : ℚ)) this
  norm_num [xPt_basis] at this

/-- On the `A₂` seed `ε₀₁ ε₁₀ = -1`. -/
theorem a2_ε_mul : a2.toSeed.ε 0 1 * a2.toSeed.ε 1 0 = -1 := by
  simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]

/-- Test (Proposition 1.8, `p = 1`, `h = 3`): at `A₂` the pentagon word `(σ₀₁ μ₀)^5` is a special
relation to the isomorphism `σ = 1`. -/
theorem a2_pentagon : a2.SpecialRelation
    (List.replicate 5 [Sum.inl 0, Sum.inr (Equiv.swap 0 1)]).flatten [Sum.inr 1] :=
  SpecialRelation.polygon 0 1 (1 : Fin 4) (by decide) (by rw [a2_ε_mul]; norm_num)

/-- A special relation whose first word has more than qTwo letters is a polygon relation. -/
theorem specialRelation_polygon_of_length {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {s : LatticeSeed I Λ} {w w' : List (I ⊕ Equiv.Perm I)}
    (h : s.SpecialRelation w w') (hl : 2 < w.length) : ∃ (a b : I) (p : Fin 4), a ≠ b ∧
      s.toSeed.ε a b * s.toSeed.ε b a = -((p : ℕ) : ℚ) ∧ w.length = 2 * ![4, 5, 6, 8] p := by
  cases h with
  | polygon a b p hab hε => exact ⟨a, b, p, hab, hε, by simp [mul_comm]⟩
  | _ => simp at hl

/-- Non-instance: at `A₂` (`ε₀₁ ε₁₀ = -1`, so `h + 2 = 5`) the length-4 word `(σ₀₁ μ₀)^4` of the
`p = 0` square is not a special relation to `σ = 1`. -/
theorem a2_not_square : ¬ a2.SpecialRelation
    (List.replicate 4 [Sum.inl 0, Sum.inr (Equiv.swap 0 1)]).flatten [Sum.inr 1] := by
  intro h
  obtain ⟨a, b, p, hab, hε, hl⟩ := specialRelation_polygon_of_length h (by simp)
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_cons,
    List.length_nil, smul_eq_mul] at hl
  have hp : p = 0 := by fin_cases p <;> simp_all
  subst hp
  have : a2.toSeed.ε a b * a2.toSeed.ε b a = -1 := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact a2_ε_mul
    · rw [mul_comm]; exact a2_ε_mul
    · exact absurd rfl hab
  rw [this] at hε
  norm_num at hε

/-- A seed isomorphism `σ` acts on X-points by `y(e'_{σa}) = x(e_a)`. -/
theorem xMap_iso_basis {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {K : Type*} [CommRing K] {s t : LatticeSeed I Λ} (e : s.Iso t) (x : Λ →+ Additive Kˣ) (a : I) :
    ((ClusterStep.xMap K (ClusterStep.iso e : s ⟶ t) x).map fun y => y (t.basis (e.σ a))) =
      some (x (s.basis a)) := by
  simp [ClusterStep.xMap, Module.Basis.equiv_apply]

/-- The `ℚ`-point `(X_1, X_2) = (p, q)` of the `A₂` X-torus, in the coordinates of `ℤ²`. -/
abbrev a2Pt (p q : ℚˣ) : (Fin 2 → ℤ) →+ Additive ℚˣ :=
  ((Pi.basisFun ℤ (Fin 2)).constr ℤ ![Additive.ofMul p, Additive.ofMul q]).toAddMonoidHom

/-- On the seed `μ₁(A₂)`: `e'₁ = -e₁`, `e'₂ = e₂` (since `[ε₂₁]₊ = 0`). -/
theorem a2Mut_basis : (a2.mutate 0 a2_hk).basis 0 = -a2.basis 0 ∧
    (a2.mutate 0 a2_hk).basis 1 = a2.basis 1 := by
  have he : a2.toSeed.ε 1 0 = -1 := by
    simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]
  have hf : max ⌊(-1 : ℚ)⌋ 0 = 0 := by norm_num
  refine ⟨by simp [mutate], by simp [mutate, he, hf]⟩

/-- The unit `2` of `ℚ`. -/
abbrev qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The unit `3` of `ℚ`. -/
abbrev qThree : ℚˣ := Units.mk0 3 three_ne_zero

/-- The X-map of the non-identity seed isomorphism `σ = (1 2) : μ₁(A₂) → A₂` at the `ℚ`-point
`(2, 3)` of `ℤ²` is `(3, 1/2)`: `y(e_{σa}) = x(e'_a)` with `e'₁ = -e₁`, `e'₂ = e₂`. -/
theorem xMap_a2MutSwap :
    ClusterStep.xMap ℚ (ClusterStep.iso a2MutSwap) (a2Pt qTwo qThree) =
      some (a2Pt qThree qTwo⁻¹) := by
  simp only [ClusterStep.xMap, Option.some.injEq]
  apply AddMonoidHom.toIntLinearMap_injective
  refine a2.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
  have hb : a2.basis = Pi.basisFun ℤ (Fin 2) := rfl
  fin_cases i
  · show a2Pt qTwo qThree ((a2.mutate 0 a2_hk).basis 1) = _
    rw [a2Mut_basis.2, hb]
    simp
  · show a2Pt qTwo qThree ((a2.mutate 0 a2_hk).basis 0) = _
    rw [a2Mut_basis.1, hb]
    simp [ofMul_inv]

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

omit [DecidableEq I] in
/-- `(e_k, e_k) = 0` for a skew form. -/
theorem form_basis_self (s : LatticeSeed I Λ) (k : I) : s.form (s.basis k) (s.basis k) = 0 := by
  have := s.form_skew (s.basis k) (s.basis k); linarith

/-- Mutation at `k` negates the column `ε_ik`: `ε'_ik = -ε_ik`. -/
theorem mutate_ε_left (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).toSeed.ε i k = -s.toSeed.ε i k := by
  by_cases hi : i = k
  · subst hi
    simp [LatticeSeed.toSeed, mutate, form_basis_self]
  · simp [LatticeSeed.toSeed, mutate, hi, form_basis_self]

/-- Mutation at `k` negates the row `ε_kj`: `ε'_kj = -ε_kj`. -/
theorem mutate_ε_right (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (j : I) :
    (s.mutate k hk).toSeed.ε k j = -s.toSeed.ε k j := by
  by_cases hj : j = k
  · subst hj
    simp [LatticeSeed.toSeed, mutate, form_basis_self]
  · simp [LatticeSeed.toSeed, mutate, hj, form_basis_self]

theorem mutate_floor_ε (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    ⌊(s.mutate k hk).toSeed.ε i k⌋ = -⌊s.toSeed.ε i k⌋ := by
  obtain ⟨n, hn⟩ := s.toSeed.ε_int i k fun h => hk h.2
  rw [mutate_ε_left, hn, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]

/-- `ε'_kj = -ε_kj` for the exchange exponents. -/
theorem mutate_exchangeExponent (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hk' : k ∉ (s.mutate k hk).frozen) (j : I) :
    (s.mutate k hk).toSeed.exchangeExponent k (Seed.integral_row hk') j = -s.toSeed.exchangeExponent k (Seed.integral_row hk) j := by
  have h1 := (s.mutate k hk).toSeed.exchangeExponent_cast k (Seed.integral_row hk') j
  have h2 := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
  rw [mutate_ε_right, ← h2] at h1
  exact_mod_cast h1

omit [DecidableEq I] in
/-- `ε_kk = 0` for the exchange exponent. -/
theorem exchangeExponent_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    s.toSeed.exchangeExponent k (Seed.integral_row hk) k = 0 := by
  have h := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) k
  rw [show s.toSeed.ε k k = 0 by simp [LatticeSeed.toSeed, form_basis_self]] at h
  exact_mod_cast h

/-- `μ_k^* X'_i`, evaluated on the basis vector `e'_i`. -/
theorem xMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K)))
    (i : I) : s.xMutation k hk x hx ((s.mutate k hk).basis i) = .ofMul (if i = k then
      (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul * (if 0 < ⌊s.toSeed.ε i k⌋ then
        (x (s.basis k)).toMul⁻¹ * hx.unit else hx.unit) ^ (-⌊s.toSeed.ε i k⌋)) := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

/-- `μ_k^* A'_i`, evaluated on the quasidual vector `f'_i`. -/
theorem aMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) (i : I) :
    s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis i) = .ofMul (if i = k then
      (a (s.quasidualBasis k)).toMul⁻¹ * ha.unit else (a (s.quasidualBasis i)).toMul) := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

theorem isTrivial_mutate_mutate_iso (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hk' : k ∉ (s.mutate k hk).frozen) (e : ((s.mutate k hk).mutate k hk').Iso s) (he : e.σ = 1) :
    ClusterTransformation.IsTrivial
      (((Quiver.Path.nil.cons (ClusterStep.mutate k hk : s ⟶ s.mutate k hk)).cons
      (ClusterStep.mutate (s := s.mutate k hk) k hk' :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk')).cons
      (ClusterStep.iso e : (s.mutate k hk).mutate k hk' ⟶ s) : s.ClusterTransformation s) := by
  intro K _
  have hσ : ∀ i, e.σ.symm i = i := fun i => by rw [he]; rfl
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.xMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.xMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine s.basis.ext fun i => ?_
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ]
    rw [xMutation_basis]
    have hv2 := IsUnit.unit_spec h2
    generalize h2.unit = U2 at hv2 ⊢
    simp only [xMutation_basis, mutate_floor_ε, if_pos, toMul_ofMul] at hv2 ⊢
    by_cases hi : i = k
    · subst hi; simp
    · set X := (x (s.basis k)).toMul
      have hu : U2 = X⁻¹ * h1.unit := Units.ext <| by
        rw [hv2, Units.val_mul, IsUnit.unit_spec, mul_add, mul_one, Units.inv_mul]; ring
      simp only [hi, if_false, inv_inv, hu]
      set n := ⌊s.toSeed.ε i k⌋
      rw [mul_assoc]
      conv_rhs => rw [← ofMul_toMul (x (s.basis i)), ← mul_one (x (s.basis i)).toMul]
      congr 2
      by_cases hn : 0 < n
      · rw [if_pos hn, if_neg (by omega), neg_neg, zpow_neg, inv_mul_cancel]
      · by_cases hn' : 0 < -n
        · rw [if_neg hn, if_pos hn', neg_neg, ← mul_assoc, mul_inv_cancel, one_mul, zpow_neg,
            inv_mul_cancel]
        · rw [show n = 0 by omega]
          simp
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.aMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.aMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine s.quasidualBasis.ext fun i => ?_
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ]
    rw [aMutation_basis]
    by_cases hi : i = k
    · subst hi
      have hA : ∀ (A A' : I → Kˣ), (∀ j, j ≠ i → A' j = A j) →
          (s.mutate i hk).toSeed.aPlus i (Seed.integral_row hk') A' = s.toSeed.aMinus i (Seed.integral_row hk) A ∧
          (s.mutate i hk).toSeed.aMinus i (Seed.integral_row hk') A' = s.toSeed.aPlus i (Seed.integral_row hk) A := by
        intro A A' hAA'
        refine ⟨Finset.prod_congr rfl fun j _ => ?_, Finset.prod_congr rfl fun j _ => ?_⟩ <;>
        · rw [mutate_exchangeExponent s i hk hk']
          by_cases hj : j = i
          · subst hj; simp [exchangeExponent_self s j hk]
          · simp [hAA' j hj]
      have hv2 := IsUnit.unit_spec h2
      obtain ⟨hp, hm⟩ := hA (fun j => (a (s.quasidualBasis j)).toMul)
        (fun j => (s.aMutation i hk a h1 ((s.mutate i hk).quasidualBasis j)).toMul)
        fun j hj => by simp [aMutation_basis, hj]
      generalize h2.unit = U2 at hv2 ⊢
      rw [hp, hm] at hv2
      have hu : U2 = h1.unit := Units.ext <| by rw [hv2, IsUnit.unit_spec, add_comm]
      simp [hu, aMutation_basis]
    · simp [hi, aMutation_basis]

theorem test_isTrivial_mutate_mutate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (e : ((s.mutate k hk).mutate k hk).Iso s) (he : e.σ = 1) :
    ClusterTransformation.IsTrivial
      (((Quiver.Path.nil.cons (ClusterStep.mutate k hk : s ⟶ s.mutate k hk)).cons
      (ClusterStep.mutate (s := s.mutate k hk) k hk :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk)).cons
      (ClusterStep.iso e : (s.mutate k hk).mutate k hk ⟶ s) : s.ClusterTransformation s) :=
  isTrivial_mutate_mutate_iso s k hk hk e he

end General

/-- The `ℚ`-point `A = q` of the rank-one seed A-torus. -/
abbrev aPt (q : ℚˣ) : rankOne.quasidualLattice →+ Additive ℚˣ :=
  (rankOne.quasidualBasis.constr ℤ fun _ => Additive.ofMul q).toAddMonoidHom

/-- The point `aPt q` has coordinate `A = q`. -/
theorem aPt_basis (q : ℚˣ) : aPt q (rankOne.quasidualBasis ()) = Additive.ofMul q :=
  Module.Basis.constr_basis (b := rankOne.quasidualBasis) (S := ℤ) (fun _ => Additive.ofMul q) ()

/-- The A-map of the mutation `μ` of the rank-one seed is defined at `A = 3` and sends it to
`A' = 2/3` (`A ↦ (A⁺ + A⁻)/A = 2/A`): its value is neither the fallback `none` nor the identity.
Catalogue: qt-def-trivial-cluster-transformation. -/
theorem aMap_mutate_rankOne :
    (ClusterStep.aMap ℚ (ClusterStep.mutate (s := rankOne) () hk) (aPt qThree)).map
      (fun b => ((b (tMut.quasidualBasis ())).toMul : ℚ)) = some (2 / 3) := by
  have hu : IsUnit (((rankOne.toSeed.aPlus () (Seed.integral_row hk) fun j =>
      (aPt qThree (rankOne.quasidualBasis j)).toMul : ℚˣ) : ℚ) +
      ((rankOne.toSeed.aMinus () (Seed.integral_row hk) fun j =>
        (aPt qThree (rankOne.quasidualBasis j)).toMul : ℚˣ) : ℚ)) := by
    rw [aPlus_eq_one rankOne rfl hk, aMinus_eq_one rankOne rfl hk]; norm_num
  simp only [ClusterStep.aMap, dif_pos hu, Option.map_some, Option.some.injEq]
  rw [aMutation_basis_self, toMul_ofMul, Units.val_mul, IsUnit.unit_spec, aPt_basis, toMul_ofMul,
    aPlus_eq_one rankOne rfl hk, aMinus_eq_one rankOne rfl hk]
  norm_num

/-- `μ(i) ≠ i` for the rank-one seed: `μ` negates the basis vector. -/
theorem tMut_ne_rankOne : tMut ≠ rankOne := by
  intro h
  have h1 : tMut.basis () = -rankOne.basis () := by
    simp only [mutate, Module.Basis.map_apply]
    exact (mutationAut_basis (s := rankOne) () ()).trans (if_pos rfl)
  have h2 := congrArg (fun v : LatticeSeed Unit (Unit → ℤ) => v.basis () ()) h
  simp only [h1] at h2
  simp at h2

/-- In any quotient of the free groupoid on seeds, the connected component of the rank-one seed
`i` contains the two distinct seeds `i` and `μ(i)` (joined by the class of `μ`). -/
theorem nontrivial_component_rankOne
    (r : HomRel (Quiver.FreeGroupoid (LatticeSeed Unit (Unit → ℤ)))) :
    Nontrivial (CategoryTheory.ConnectedComponents.mk
      (⟨⟨rankOne⟩⟩ : CategoryTheory.Quotient r)).Component := by
  let f : (⟨⟨rankOne⟩⟩ : CategoryTheory.Quotient r) ⟶ ⟨⟨tMut⟩⟩ :=
    (CategoryTheory.Quotient.functor r).map ((Quiver.FreeGroupoid.of _).map
      (ClusterStep.mutate (s := rankOne) () hk))
  refine nontrivial_of_ne (⟨⟨⟨rankOne⟩⟩, rfl⟩ :
      (CategoryTheory.ConnectedComponents.mk (⟨⟨rankOne⟩⟩ : CategoryTheory.Quotient r)).Component)
    ⟨⟨⟨tMut⟩⟩, Quotient.sound' (Zigzag.of_hom f).symm⟩ fun h => ?_
  exact tMut_ne_rankOne (congrArg (fun x => (x.obj.as.as : LatticeSeed Unit (Unit → ℤ))) h).symm

/-- The component `G_{|i|}` of the rank-one seed has two distinct objects, `i` and `μ(i)`: it is
neither the empty nor the one-point type.
Catalogue: qt-def-cluster-modular-group. -/
theorem gComp_nontrivial :
    Nontrivial (ClusterModularGroupoid.Component rankOne) :=
  nontrivial_component_rankOne _

/-- The component `Ĝ_{|i|}` of the rank-one seed has two distinct objects, `i` and `μ(i)`: it is
neither the empty nor the one-point type.
Catalogue: qt-def-special-cluster-modular-group. -/
theorem sComp_ntriv :
    Nontrivial (SpecialClusterModularGroupoid.Component rankOne) :=
  nontrivial_component_rankOne _

/-- The parity sign of a label: `-1` for a mutation, `1` for a seed isomorphism. -/
def labelSign : Unit ⊕ Equiv.Perm Unit → ℤˣ
  | .inl _ => -1
  | .inr _ => 1

/-- The parity sign of a word: the product of the signs of its letters. -/
def wordSign (w : List (Unit ⊕ Equiv.Perm Unit)) : ℤˣ := (w.map labelSign).prod

/-- The parity of elementary transformations of rank-one seeds, as a prefunctor to `ℤˣ`. -/
def parityPrefunctor : LatticeSeed Unit (Unit → ℤ) ⥤q SingleObj ℤˣ where
  obj _ := SingleObj.star _
  map e := labelSign (ClusterStep.label e)

/-- The parity of a path, composed in the free groupoid, is the parity sign of its word. -/
theorem parity_lift_map_composePath {v w : LatticeSeed Unit (Unit → ℤ)}
    (c : v.ClusterTransformation w) :
    (Quiver.FreeGroupoid.lift parityPrefunctor).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) = (wordSign c.word : ℤˣ) := by
  induction c with
  | nil => exact (Quiver.FreeGroupoid.lift parityPrefunctor).map_id _
  | cons c e ih =>
    rw [Prefunctor.mapPath_cons, composePath_cons, Functor.map_comp, ih, SingleObj.comp_as_mul]
    have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec parityPrefunctor) e
    rw [Quiver.homOfEq_rfl] at h
    rw [show (Quiver.FreeGroupoid.lift parityPrefunctor).map ((Quiver.FreeGroupoid.of _).map e) =
      parityPrefunctor.map e from h]
    show labelSign (ClusterStep.label e) * wordSign (ClusterTransformation.word c) =
      wordSign (ClusterTransformation.word (c.cons e))
    simp only [wordSign, ClusterTransformation.word, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_comm _ _

/-- In rank one the special relations preserve the parity of the number of mutations (the polygon
relations need two distinct indices and do not occur). -/
theorem wordSign_eq_of_specialRelation {v : LatticeSeed Unit (Unit → ℤ)}
    {w w' : List (Unit ⊕ Equiv.Perm Unit)} (h : v.SpecialRelation w w') :
    wordSign w = wordSign w' := by
  cases h with
  | polygon a b p hab hε => exact absurd (Subsingleton.elim a b) hab
  | _ => simp [wordSign, labelSign]

/-- The parity functor `Ĝ → ℤˣ` on rank-one seeds. -/
def parityFunctor : SpecialClusterModularGroupoid Unit (Unit → ℤ) ⥤ SingleObj ℤˣ :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift parityPrefunctor) (by
    rintro _ _ _ _ ⟨c, c', h⟩
    rw [parity_lift_map_composePath, parity_lift_map_composePath,
      wordSign_eq_of_specialRelation h])

/-- The loop `μ` closed up by `σ = 1` has one mutation, so parity `-1`. -/
theorem wordSign_cMut : wordSign cMut.word = -1 := by
  simp [wordSign, cMut, ClusterTransformation.word, ClusterStep.label, labelSign]

/-- The rank-one special cluster modular group `Γ̂_i` is non-trivial: the class of `μ` closed up by
`σ = 1` has parity `-1`, so it is not `1`; this rules out the one-point (trivial group) value.
Catalogue: qt-def-special-cluster-modular-group. -/
theorem nontrivial_specialClusterModularGroup_rankOne :
    Nontrivial rankOne.SpecialClusterModularGroup := by
  let g : (⟨⟨rankOne⟩⟩ : SpecialClusterModularGroupoid Unit (Unit → ℤ)) ⟶ ⟨⟨rankOne⟩⟩ :=
    (CategoryTheory.Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath cMut))
  refine ⟨⟨(Groupoid.isoEquivHom _ _).symm g, 1, fun hg => ?_⟩⟩
  have hg' : g = 𝟙 _ := congrArg Iso.hom hg
  have h1 := congrArg parityFunctor.map hg'
  rw [parityFunctor.map_id] at h1
  have h2 : wordSign cMut.word = 1 := (parity_lift_map_composePath cMut).symm.trans h1
  rw [wordSign_cMut] at h2
  exact absurd h2 (by decide)

end ClusterEnsemble.LatticeSeed.Sanity

namespace ModularGroupTerms

open ClusterEnsemble ClusterEnsemble.LatticeSeed ClusterEnsemble.LatticeSeed.Sanity

/-- On the mutated `A₂` seed `μ₁(A₂)`, `(e'₁, e'₂)' = -1`, read off the seed isomorphism
`σ = (1 2)`. -/
theorem a2Mut_form_zero_one :
    (a2.mutate 0 a2_hk).form ((a2.mutate 0 a2_hk).basis 0) ((a2.mutate 0 a2_hk).basis 1) = -1 := by
  have h := a2MutSwap.form_eq 0 1
  have h10 : a2MutSwap.σ 0 = 1 := rfl
  have h01 : a2MutSwap.σ 1 = 0 := rfl
  rw [h10, h01, a2_form] at h
  rw [← h]
  simp

/-- Separation: every seed isomorphism `μ₁(A₂) → A₂` is the transposition `σ = (1 2)`; in
particular no isomorphism with `σ = 1` exists, since `(e'₁, e'₂)' = -1` while `(e₁, e₂) = 1`. -/
theorem iso_a2Mut_sigma_eq_swap (e : (a2.mutate 0 a2_hk).Iso a2) :
    e.σ = Equiv.swap 0 1 := by
  have hf := e.form_eq 0 1
  rw [a2Mut_form_zero_one] at hf
  have h0 : e.σ 0 = 1 := by
    by_contra h
    have h0' : e.σ 0 = 0 := by
      revert h; generalize e.σ 0 = i; fin_cases i <;> simp
    have h1' : e.σ 1 = 1 := by
      have hne : e.σ 1 ≠ e.σ 0 := fun h => by simpa using e.σ.injective h
      rw [h0'] at hne
      revert hne; generalize e.σ 1 = i; fin_cases i <;> simp
    rw [h0', h1', a2_form] at hf
    norm_num at hf
  have h1 : e.σ 1 = 0 := by
    have hne : e.σ 1 ≠ e.σ 0 := fun h => by simpa using e.σ.injective h
    rw [h0] at hne
    revert hne; generalize e.σ 1 = i; fin_cases i <;> simp
  ext i
  fin_cases i
  · simp [h0]
  · simp [h1]

/-- Separation at the witness: the seed isomorphism `a2MutSwap` is not the identity
relabelling. -/
theorem a2MutSwap_sigma_ne_one : a2MutSwap.σ ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp [a2MutSwap] at this

/-- The X-map of the seed isomorphism `a2MutSwap` is defined at every `ℚ`-point, injective and
surjective: a bijection of the `ℚ`-points of the two seed X-tori. -/
theorem xMap_a2MutSwap_total_bijective :
    (∀ x, ∃ y, ClusterStep.xMap ℚ (ClusterStep.iso a2MutSwap) x = some y) ∧
    (∀ x x' y, ClusterStep.xMap ℚ (ClusterStep.iso a2MutSwap) x = some y →
      ClusterStep.xMap ℚ (ClusterStep.iso a2MutSwap) x' = some y → x = x') ∧
    ∀ y, ∃ x, ClusterStep.xMap ℚ (ClusterStep.iso a2MutSwap) x = some y := by
  set φ := a2.basis.equiv (a2.mutate 0 a2_hk).basis a2MutSwap.σ.symm
  refine ⟨fun x => ⟨_, rfl⟩, fun x x' y hx hx' => ?_, fun y => ?_⟩
  · simp only [ClusterStep.xMap, Option.some.injEq] at hx hx'
    rw [← hx'] at hx
    refine AddMonoidHom.ext fun v => ?_
    have := DFunLike.congr_fun hx (φ.symm v)
    change x (φ (φ.symm v)) = x' (φ (φ.symm v)) at this
    rwa [LinearEquiv.apply_symm_apply] at this
  · refine ⟨y.comp φ.symm.toLinearMap.toAddMonoidHom, ?_⟩
    simp only [ClusterStep.xMap, Option.some.injEq]
    refine AddMonoidHom.ext fun v => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe]
    show y (φ.symm (φ v)) = y v
    rw [LinearEquiv.symm_apply_apply]

/-- `ε_ab` of the `A₂` seed. -/
theorem a2_ε (a b : Fin 2) : a2.toSeed.ε a b = !![(0 : ℚ), 1; -1, 0] a b := by
  fin_cases a <;> fin_cases b <;>
    simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed, Pi.single_apply, Fin.sum_univ_two]

/-- `⌊−1⌋ = −1` in `ℚ`. -/
theorem floor_neg_one' : ⌊(-1 : ℚ)⌋ = -1 := by
  rw [Int.floor_neg, Int.ceil_one]

/-- The loop `μ = σ₁₂ ∘ μ₁ : A₂ → μ₁(A₂) → A₂`: the mutation at the first vertex followed by the
seed isomorphism `a2MutSwap`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, p. 23, Case A₂. -/
noncomputable def a2Loop : a2.ClusterTransformation a2 :=
  (Quiver.Path.nil.cons (ClusterStep.mutate 0 a2_hk : a2 ⟶ a2.mutate 0 a2_hk)).cons
    (ClusterStep.iso a2MutSwap : a2.mutate 0 a2_hk ⟶ a2)

/-- The fifth power `μ⁵` of the loop `a2Loop`, the transformation of Corollary 2.18.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, Corollary 2.18. -/
noncomputable def a2Loop5 : a2.ClusterTransformation a2 :=
  a2Loop.comp (a2Loop.comp (a2Loop.comp (a2Loop.comp a2Loop)))

/-- The word of `μ⁵` is the pentagon word `(σ₁₂ μ₁)⁵` of Proposition 1.8. -/
theorem a2Loop5_word :
    a2Loop5.word = (List.replicate 5 [.inl 0, .inr (Equiv.swap 0 1)]).flatten := rfl

/-- The loop `μ⁵` is a special relation at `A₂` with the identity relabelling. -/
theorem a2Loop5_specialRelation : a2.SpecialRelation a2Loop5.word [.inr 1] := by
  rw [a2Loop5_word]; exact a2_pentagon

/-- One pass of `μ` on a `K`-point `x` with `X = (X_1, X_2)`: defined only if `1 + X_1 ∈ Kˣ`,
and then `μ(X_1, X_2) = (X_2 (1 + X_1), X_1⁻¹)`. -/
theorem a2Loop_fst {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (a2Loop.toriMap K).1 x = some y) :
    ∃ hu : IsUnit (1 + ((x (a2.basis 0)).toMul : K)),
      (y (a2.basis 0)).toMul = (x (a2.basis 1)).toMul * hu.unit ∧
        (y (a2.basis 1)).toMul = (x (a2.basis 0)).toMul⁻¹ := by
  simp only [a2Loop, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with hu
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  refine ⟨hu, ?_, ?_⟩
  · simp [Module.Basis.equiv_apply, a2MutSwap, xMutation, a2_ε, floor_neg_one']
  · simp [Module.Basis.equiv_apply, a2MutSwap, xMutation, a2_ε]

/-- `μ` in the coordinates of `K`: `X'_1 = X_2 (1 + X_1)` and `X'_2 X_1 = 1`. -/
theorem a2Loop_fst_val {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (a2Loop.toriMap K).1 x = some y) :
    ((y (a2.basis 0)).toMul : K) =
        (x (a2.basis 1)).toMul * (1 + ((x (a2.basis 0)).toMul : K)) ∧
      ((y (a2.basis 1)).toMul : K) * (x (a2.basis 0)).toMul = 1 := by
  obtain ⟨hu, h0, h1⟩ := a2Loop_fst x y h
  exact ⟨by rw [h0, Units.val_mul, IsUnit.unit_spec], by rw [h1, Units.inv_mul]⟩

/-- `μ` is defined at every `K`-point with `1 + X_1 ∈ Kˣ`. -/
theorem a2Loop_fst_isSome {K : Type} [CommRing K] (x : (Fin 2 → ℤ) →+ Additive Kˣ)
    (hu : IsUnit (1 + ((x (a2.basis 0)).toMul : K))) :
    ∃ y, (a2Loop.toriMap K).1 x = some y := by
  simp only [a2Loop, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap]
  rw [dif_pos hu]
  exact ⟨_, rfl⟩

/-- The X-map of a composite is the composite of the X-maps (where defined). -/
theorem toriMap_fst_comp' {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (K : Type) [CommRing K] {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) :
    (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation u)).1 =
      fun x => ((c.toriMap K).1 x).bind (d.toriMap K).1 := by
  funext x
  induction d with
  | nil => show (c.toriMap K).1 x = _; cases (c.toriMap K).1 x <;> rfl
  | cons d e ih =>
    simp only [Quiver.Path.comp_cons, ClusterTransformation.toriMap, ih, Option.bind_assoc]

/-- First theorem (Corollary 2.18, `μ⁵ = Id`, on X-coordinates): over every commutative ring `K`,
the X-map of `μ⁵ = (σ₁₂ ∘ μ₁)⁵` at the `A₂` seed sends each `K`-point at which it is defined to
itself.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, Corollary 2.18. -/
theorem a2Loop5_xMap_eq {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (a2Loop5.toriMap K).1 x = some y) : y = x := by
  rw [a2Loop5, toriMap_fst_comp', toriMap_fst_comp', toriMap_fst_comp', toriMap_fst_comp'] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y1, h1, y2, h2, y3, h3, y4, h4, h5⟩ := h
  obtain ⟨hP1, hQ1⟩ := a2Loop_fst_val _ _ h1
  obtain ⟨hP2, hQ2⟩ := a2Loop_fst_val _ _ h2
  obtain ⟨hP3, hQ3⟩ := a2Loop_fst_val _ _ h3
  obtain ⟨hP4, hQ4⟩ := a2Loop_fst_val _ _ h4
  obtain ⟨hP5, hQ5⟩ := a2Loop_fst_val _ _ h5
  obtain ⟨hu, -⟩ := a2Loop_fst x y1 h1
  set P0 := ((x (a2.basis 0)).toMul : K)
  set Q0 := ((x (a2.basis 1)).toMul : K)
  set P1 := ((y1 (a2.basis 0)).toMul : K)
  set Q1 := ((y1 (a2.basis 1)).toMul : K)
  set P2 := ((y2 (a2.basis 0)).toMul : K)
  set Q2 := ((y2 (a2.basis 1)).toMul : K)
  set P3 := ((y3 (a2.basis 0)).toMul : K)
  set Q3 := ((y3 (a2.basis 1)).toMul : K)
  set P4 := ((y4 (a2.basis 0)).toMul : K)
  set Q4 := ((y4 (a2.basis 1)).toMul : K)
  set P5 := ((y (a2.basis 0)).toMul : K)
  set Q5 := ((y (a2.basis 1)).toMul : K)
  have k1 : P0 * P2 = 1 + P1 := by linear_combination P0 * hP2 + (1 + P1) * hQ1
  have k2 : P1 * P3 = 1 + P2 := by linear_combination P1 * hP3 + (1 + P2) * hQ2
  have k3 : P2 * P4 = 1 + P3 := by linear_combination P2 * hP4 + (1 + P3) * hQ3
  have k4 : P3 * P5 = 1 + P4 := by linear_combination P3 * hP5 + (1 + P4) * hQ4
  have hP : P5 = P0 := by
    have hz : (P2 * P3) * (P5 - P0) = 0 := by linear_combination P2 * k4 + k3 - P3 * k1 - k2
    exact sub_eq_zero.1 (((Units.isUnit _).mul (Units.isUnit _)).mul_right_eq_zero.1 hz)
  have m1 : Q0 * P0 * P3 = 1 + Q0 := by
    have hz : (1 + P0) * (Q0 * P0 * P3 - (1 + Q0)) = 0 := by
      linear_combination (1 - P0 * P3) * hP1 + P0 * k2 + k1
    exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 hz)
  have m2 : Q0 * (1 + P3) = P2 := by
    have hz : P0 * (Q0 * (1 + P3) - P2) = 0 := by linear_combination m1 - k1 - hP1
    exact sub_eq_zero.1 ((Units.isUnit _).mul_right_eq_zero.1 hz)
  have m3 : Q0 * P4 = 1 := by
    have hz : P2 * (Q0 * P4 - 1) = 0 := by linear_combination Q0 * k3 + m2
    exact sub_eq_zero.1 ((Units.isUnit _).mul_right_eq_zero.1 hz)
  have hQ : Q5 = Q0 := by linear_combination Q0 * hQ5 - Q5 * m3
  apply AddMonoidHom.toIntLinearMap_injective
  refine a2.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  refine Additive.toMul.injective (Units.ext ?_)
  fin_cases i
  · exact hP
  · exact hQ

/-- One pass of `μ` keeps a `ℚ`-point with positive coordinates defined and positive. -/
theorem a2Loop_fst_pos (x : (Fin 2 → ℤ) →+ Additive ℚˣ)
    (h0 : 0 < ((x (a2.basis 0)).toMul : ℚ)) (h1 : 0 < ((x (a2.basis 1)).toMul : ℚ)) :
    ∃ y, (a2Loop.toriMap ℚ).1 x = some y ∧ 0 < ((y (a2.basis 0)).toMul : ℚ) ∧
      0 < ((y (a2.basis 1)).toMul : ℚ) := by
  have hu : IsUnit (1 + ((x (a2.basis 0)).toMul : ℚ)) :=
    isUnit_iff_ne_zero.2 (by positivity)
  obtain ⟨y, hy⟩ := a2Loop_fst_isSome x hu
  obtain ⟨hP, hQ⟩ := a2Loop_fst_val x y hy
  refine ⟨y, hy, by rw [hP]; positivity, ?_⟩
  have hQ' : ((y (a2.basis 1)).toMul : ℚ) = (((x (a2.basis 0)).toMul : ℚ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hQ
  rw [hQ']; positivity

/-- Non-vacuity of the first theorem: at every `ℚ`-point with positive coordinates `μ⁵` is defined
and returns the point itself. -/
theorem a2Loop5_xMap_pos (x : (Fin 2 → ℤ) →+ Additive ℚˣ)
    (h0 : 0 < ((x (a2.basis 0)).toMul : ℚ)) (h1 : 0 < ((x (a2.basis 1)).toMul : ℚ)) :
    (a2Loop5.toriMap ℚ).1 x = some x := by
  obtain ⟨y1, e1, p1, q1⟩ := a2Loop_fst_pos x h0 h1
  obtain ⟨y2, e2, p2, q2⟩ := a2Loop_fst_pos y1 p1 q1
  obtain ⟨y3, e3, p3, q3⟩ := a2Loop_fst_pos y2 p2 q2
  obtain ⟨y4, e4, p4, q4⟩ := a2Loop_fst_pos y3 p3 q3
  obtain ⟨y5, e5, -, -⟩ := a2Loop_fst_pos y4 p4 q4
  have h : (a2Loop5.toriMap ℚ).1 x = some y5 := by
    rw [a2Loop5, toriMap_fst_comp', toriMap_fst_comp', toriMap_fst_comp', toriMap_fst_comp']
    simp only [e1, e2, e3, e4, e5, Option.bind_some]
  rw [h, a2Loop5_xMap_eq x y5 h]

/-- Separation: a single pass `μ = σ₁₂ ∘ μ₁` is not the identity on X-coordinates; at the
`ℚ`-point `X = (1, 1)` it gives `X'_1 = 2`. So the period-five statement is not a statement about
the identity map. -/
theorem a2Loop_xMap_ne :
    ∃ y, (a2Loop.toriMap ℚ).1 0 = some y ∧ y ≠ 0 := by
  have hu : IsUnit (1 + (((0 : (Fin 2 → ℤ) →+ Additive ℚˣ) (a2.basis 0)).toMul : ℚ)) := by
    norm_num
  obtain ⟨y, hy⟩ := a2Loop_fst_isSome 0 hu
  refine ⟨y, hy, fun hy0 => ?_⟩
  have h0 := (a2Loop_fst_val 0 y hy).1
  rw [hy0] at h0
  norm_num at h0

/-- The exchange exponents `ε_{1i}` of the `A₂` seed: `ε₁₁ = 0`, `ε₁₂ = 1`. -/
theorem a2_exchangeExponent (i : Fin 2) :
    a2.toSeed.exchangeExponent 0 (Seed.integral_row a2_hk) i = ![0, 1] i := by
  have h := a2.toSeed.exchangeExponent_cast 0 (Seed.integral_row a2_hk) i
  rw [a2_ε] at h
  fin_cases i <;> simp [-Seed.exchangeExponent_cast] at h ⊢ <;> exact_mod_cast h

/-- `A⁺_1 = A_2` at the `A₂` seed. -/
theorem a2_aPlus {K : Type} [CommRing K] (A : Fin 2 → Kˣ) :
    a2.toSeed.aPlus 0 (Seed.integral_row a2_hk) A = A 1 := by
  simp [Seed.aPlus, Fin.prod_univ_two, a2_exchangeExponent]

/-- `A⁻_1 = 1` at the `A₂` seed. -/
theorem a2_aMinus {K : Type} [CommRing K] (A : Fin 2 → Kˣ) :
    a2.toSeed.aMinus 0 (Seed.integral_row a2_hk) A = 1 := by
  simp [Seed.aMinus, Fin.prod_univ_two, a2_exchangeExponent]

/-- One pass of `μ` on a `K`-point `a` of the A-torus with `A = (A_1, A_2)`: defined only if
`A_2 + 1 ∈ Kˣ`, and then `μ(A_1, A_2) = (A_2, (A_2 + 1)/A_1)`. -/
theorem a2Loop_snd {K : Type} [CommRing K] (a b : a2.quasidualLattice →+ Additive Kˣ)
    (h : (a2Loop.toriMap K).2 a = some b) :
    ((b (a2.quasidualBasis 0)).toMul : K) = (a (a2.quasidualBasis 1)).toMul ∧
      ((b (a2.quasidualBasis 1)).toMul : K) * (a (a2.quasidualBasis 0)).toMul =
        (a (a2.quasidualBasis 1)).toMul + 1 := by
  simp only [a2Loop, ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
  split_ifs at h with hu
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  have hv := IsUnit.unit_spec hu
  generalize hu.unit = U at hv ⊢
  rw [a2_aPlus, a2_aMinus, Units.val_one] at hv
  refine ⟨?_, ?_⟩
  · simp [Module.Basis.equiv_apply, a2MutSwap, aMutation_basis]
  · have key : ∀ (u : Kˣ) (c : K), ((u⁻¹ : Kˣ) : K) * c * u = c := fun u c => by
      rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    simp [Module.Basis.equiv_apply, a2MutSwap, aMutation_basis, a2_aPlus, a2_aMinus, key]

/-- Over every commutative ring `K`, the A-map of `μ⁵` sends each `K`-point at which it is defined
to itself (the period-five recurrence `A_{n+1} A_{n-1} = 1 + A_n`). -/
theorem a2Loop5_aMap_eq {K : Type} [CommRing K] (a b : a2.quasidualLattice →+ Additive Kˣ)
    (h : (a2Loop5.toriMap K).2 a = some b) : b = a := by
  have hc : ∀ {s t u : LatticeSeed (Fin 2) (Fin 2 → ℤ)} (c : s.ClusterTransformation t)
      (d : t.ClusterTransformation u),
      (ClusterTransformation.toriMap K (c.comp d : s.ClusterTransformation u)).2 =
        fun z => ((c.toriMap K).2 z).bind (d.toriMap K).2 := by
    intro s t u c d
    funext z
    induction d with
    | nil => show (c.toriMap K).2 z = _; cases (c.toriMap K).2 z <;> rfl
    | cons d e ih =>
      simp only [Quiver.Path.comp_cons, ClusterTransformation.toriMap, ih, Option.bind_assoc]
  rw [a2Loop5, hc, hc, hc, hc] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y1, h1, y2, h2, y3, h3, y4, h4, h5⟩ := h
  obtain ⟨hP1, hQ1⟩ := a2Loop_snd _ _ h1
  obtain ⟨hP2, hQ2⟩ := a2Loop_snd _ _ h2
  obtain ⟨hP3, hQ3⟩ := a2Loop_snd _ _ h3
  obtain ⟨hP4, hQ4⟩ := a2Loop_snd _ _ h4
  obtain ⟨hP5, hQ5⟩ := a2Loop_snd _ _ h5
  set A := ((a (a2.quasidualBasis 0)).toMul : K)
  set B := ((a (a2.quasidualBasis 1)).toMul : K)
  set q1 := ((y1 (a2.quasidualBasis 1)).toMul : K)
  set q2 := ((y2 (a2.quasidualBasis 1)).toMul : K)
  set q3 := ((y3 (a2.quasidualBasis 1)).toMul : K)
  set q4 := ((y4 (a2.quasidualBasis 1)).toMul : K)
  set q5 := ((b (a2.quasidualBasis 1)).toMul : K)
  have r1 : q1 * A = B + 1 := hQ1
  have r2 : q2 * B = q1 + 1 := by rw [← hP1]; exact hQ2
  have r3 : q3 * q1 = q2 + 1 := by rw [← hP2]; exact hQ3
  have r4 : q4 * q2 = q3 + 1 := by rw [← hP3]; exact hQ4
  have r5 : q5 * q3 = q4 + 1 := by rw [← hP4]; exact hQ5
  have hq1 : IsUnit q1 := Units.isUnit _
  have hq2 : IsUnit q2 := Units.isUnit _
  have hq3 : IsUnit q3 := Units.isUnit _
  have hB : IsUnit B := Units.isUnit _
  have m1 : B * q3 = 1 + A := by
    have hz : q1 * (B * q3 - (1 + A)) = 0 := by linear_combination B * r3 + r2 - r1
    exact sub_eq_zero.1 (hq1.mul_right_eq_zero.1 hz)
  have m2 : q4 = A := by
    have hz : (B * q2) * (q4 - A) = 0 := by linear_combination B * r4 + m1 - A * r2 - r1
    exact sub_eq_zero.1 ((hB.mul hq2).mul_right_eq_zero.1 hz)
  have m3 : q5 = B := by
    have hz : q3 * (q5 - B) = 0 := by linear_combination r5 + m2 - m1
    exact sub_eq_zero.1 (hq3.mul_right_eq_zero.1 hz)
  apply AddMonoidHom.toIntLinearMap_injective
  refine a2.quasidualBasis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  refine Additive.toMul.injective (Units.ext ?_)
  fin_cases i
  · show ((b (a2.quasidualBasis 0)).toMul : K) = A
    rw [hP5]; exact m2
  · exact m3

/-- First theorem (Corollary 2.18 and Proposition 1.8, eq. (16), at `A₂`): the loop
`μ⁵ = (σ₁₂ ∘ μ₁)⁵` at the `A₂` seed is a trivial cluster transformation, on X- and A-coordinates
over every commutative ring.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, Corollary 2.18
and Proposition 1.8. -/
theorem a2Loop5_isTrivial : a2Loop5.IsTrivial := fun _ _ =>
  ⟨fun x y h => a2Loop5_xMap_eq x y h, fun a b h => a2Loop5_aMap_eq a b h⟩

/-- In the cluster modular groupoid `G`, the class of the loop `μ⁵` at the `A₂` seed is the
identity, so the class of `μ = σ₁₂ ∘ μ₁` in the cluster modular group `Γ_{A₂}` has order dividing
five. -/
theorem a2Loop5_class_eq_id :
    (CategoryTheory.Quotient.functor TrivialHomRel).map
      (CategoryTheory.composePath ((Quiver.FreeGroupoid.of _).mapPath a2Loop5)) =
        CategoryTheory.CategoryStruct.id _ :=
  (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ a2Loop5_isTrivial)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- Separation: the single loop `μ = σ₁₂ ∘ μ₁` is not a trivial cluster transformation (its X-map
moves the `ℚ`-point `X = (1, 1)`). -/
theorem not_isTrivial_a2Loop : ¬ a2Loop.IsTrivial := by
  intro h
  obtain ⟨y, hy, hne⟩ := a2Loop_xMap_ne
  exact hne ((h ℚ).1 0 y hy)

/-- The powers `μⁿ` of the loop `μ = σ₁₂ ∘ μ₁` at the `A₂` seed, `μ⁰ = 𝟙`, `μⁿ⁺¹ = μⁿ μ`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, Corollary 2.18. -/
noncomputable def a2LoopPow : ℕ → a2.ClusterTransformation a2
  | 0 => Quiver.Path.nil
  | n + 1 => (a2LoopPow n).comp a2Loop

/-- The X-map of `μⁿ⁺¹` is that of `μⁿ` followed by that of `μ`. -/
theorem a2LoopPow_succ_fst (n : ℕ) (x : (Fin 2 → ℤ) →+ Additive ℚˣ) :
    ((a2LoopPow (n + 1)).toriMap ℚ).1 x = (((a2LoopPow n).toriMap ℚ).1 x).bind
      (a2Loop.toriMap ℚ).1 := by
  rw [a2LoopPow, toriMap_fst_comp']

/-- The X-maps of `μ`, `μ²`, `μ³`, `μ⁴` move the `ℚ`-point `X = (1, 1)`, along the orbit
`(1, 1) ↦ (2, 1) ↦ (3, 1/2) ↦ (2, 1/3) ↦ (1, 1/2)`. -/
theorem a2LoopPow_moves (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ y, ((a2LoopPow n).toriMap ℚ).1 0 = some y ∧ y ≠ 0 := by
  have z0 : (((0 : (Fin 2 → ℤ) →+ Additive ℚˣ) (a2.basis 0)).toMul : ℚ) = 1 := by simp
  have z1 : (((0 : (Fin 2 → ℤ) →+ Additive ℚˣ) (a2.basis 1)).toMul : ℚ) = 1 := by simp
  obtain ⟨y1, e1, p1, q1⟩ := a2Loop_fst_pos 0 (by rw [z0]; norm_num) (by rw [z1]; norm_num)
  obtain ⟨y2, e2, p2, q2⟩ := a2Loop_fst_pos y1 p1 q1
  obtain ⟨y3, e3, p3, q3⟩ := a2Loop_fst_pos y2 p2 q2
  obtain ⟨y4, e4, -, -⟩ := a2Loop_fst_pos y3 p3 q3
  obtain ⟨hP1, hQ1⟩ := a2Loop_fst_val _ _ e1
  obtain ⟨hP2, hQ2⟩ := a2Loop_fst_val _ _ e2
  obtain ⟨hP3, hQ3⟩ := a2Loop_fst_val _ _ e3
  obtain ⟨-, hQ4⟩ := a2Loop_fst_val _ _ e4
  rw [z0, z1] at hP1
  rw [z0] at hQ1
  have v1 : ((y1 (a2.basis 0)).toMul : ℚ) = 2 := by rw [hP1]; norm_num
  have w1 : ((y1 (a2.basis 1)).toMul : ℚ) = 1 := by simpa using hQ1
  have v2 : ((y2 (a2.basis 0)).toMul : ℚ) = 3 := by rw [hP2, v1, w1]; norm_num
  have w2 : ((y2 (a2.basis 1)).toMul : ℚ) = 1 / 2 := by
    rw [v1] at hQ2; linarith
  have v3 : ((y3 (a2.basis 0)).toMul : ℚ) = 2 := by rw [hP3, v2, w2]; norm_num
  have w4 : ((y4 (a2.basis 1)).toMul : ℚ) = 1 / 2 := by
    rw [v3] at hQ4; linarith
  have c1 : ((a2LoopPow 1).toriMap ℚ).1 0 = some y1 := by
    rw [a2LoopPow_succ_fst]; exact e1
  have c2 : ((a2LoopPow 2).toriMap ℚ).1 0 = some y2 := by
    rw [a2LoopPow_succ_fst, c1, Option.bind_some]; exact e2
  have c3 : ((a2LoopPow 3).toriMap ℚ).1 0 = some y3 := by
    rw [a2LoopPow_succ_fst, c2, Option.bind_some]; exact e3
  have c4 : ((a2LoopPow 4).toriMap ℚ).1 0 = some y4 := by
    rw [a2LoopPow_succ_fst, c3, Option.bind_some]; exact e4
  interval_cases n
  · exact ⟨y1, c1, fun e => by rw [e, z0] at v1; norm_num at v1⟩
  · exact ⟨y2, c2, fun e => by rw [e, z0] at v2; norm_num at v2⟩
  · exact ⟨y3, c3, fun e => by rw [e, z0] at v3; norm_num at v3⟩
  · exact ⟨y4, c4, fun e => by rw [e, z1] at w4; norm_num at w4⟩

/-- Period exactly five on paths: `μ`, `μ²`, `μ³`, `μ⁴` are not trivial cluster transformations,
while `μ⁵` is (`a2Loop5_isTrivial`). -/
theorem not_isTrivial_a2LoopPow (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ¬ (a2LoopPow n).IsTrivial := by
  intro h
  obtain ⟨y, hy, hne⟩ := a2LoopPow_moves n h1 h4
  exact hne ((h ℚ).1 0 y hy)

noncomputable section Positive

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The positive `ℚ`-points of the X-torus `Hom(Λ, ℚˣ)`: those with positive values. -/
def PosPt (Λ : Type) [AddCommGroup Λ] : Type :=
  {x : Λ →+ Additive ℚˣ // ∀ v, 0 < ((x v).toMul : ℚ)}

omit [DecidableEq I] in
/-- A point positive on a basis is positive everywhere. -/
theorem pos_of_basis (b : Module.Basis I ℤ Λ) (x : Λ →+ Additive ℚˣ)
    (h : ∀ i, 0 < ((x (b i)).toMul : ℚ)) (v : Λ) : 0 < ((x v).toMul : ℚ) := by
  rw [← b.sum_repr v, map_sum, toMul_sum, Units.coe_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]
  exact zpow_pos (h i) _

/-- The unit `1 + X_k` at a positive point. -/
def onePlus (s : LatticeSeed I Λ) (k : I) (x : PosPt Λ) : ℚˣ :=
  Units.mk0 (1 + ((x.1 (s.basis k)).toMul : ℚ)) (by linarith [x.2 (s.basis k)])

/-- The exponent of the shear: `0` at `k`, `⌊ε_ik⌋` elsewhere. -/
def shearExp (s : LatticeSeed I Λ) (k i : I) : ℤ := if i = k then 0 else ⌊s.toSeed.ε i k⌋

/-- The shear `X_i ↦ X_i (1 + X_k)^{m ε_ik}` of a positive point, in the coordinates of `s`. -/
def shearHom (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) : Λ →+ Additive ℚˣ :=
  (s.basis.constr ℤ fun i => Additive.ofMul
    ((x.1 (s.basis i)).toMul * onePlus s k x ^ (m * shearExp s k i))).toAddMonoidHom

/-- The shear on the basis vector `e_i`. -/
theorem shearHom_basis (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) (i : I) :
    shearHom s k m x (s.basis i) = Additive.ofMul
      ((x.1 (s.basis i)).toMul * onePlus s k x ^ (m * shearExp s k i)) := by
  simp only [shearHom, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

/-- The shear of a positive point. -/
def shear (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) : PosPt Λ :=
  ⟨shearHom s k m x, pos_of_basis s.basis _ fun i => by
    rw [shearHom_basis, toMul_ofMul, Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact mul_pos (x.2 _) (zpow_pos (by simp [onePlus]; linarith [x.2 (s.basis k)]) _)⟩

/-- The shear fixes `X_k`. -/
theorem shear_basis_self (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) :
    (shear s k m x).1 (s.basis k) = x.1 (s.basis k) := by
  simp [shear, shearHom_basis, shearExp]

/-- The shear fixes `1 + X_k`. -/
theorem onePlus_shear (s : LatticeSeed I Λ) (k : I) (m : ℤ) (x : PosPt Λ) :
    onePlus s k (shear s k m x) = onePlus s k x := by
  ext; simp only [onePlus, Units.val_mk0, shear_basis_self]

/-- Shears at `k` compose by adding exponents. -/
theorem shear_shear (s : LatticeSeed I Λ) (k : I) (m m' : ℤ) (x : PosPt Λ) :
    shear s k m' (shear s k m x) = shear s k (m + m') x := by
  apply Subtype.ext
  apply AddMonoidHom.toIntLinearMap_injective
  refine s.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  show shearHom s k m' (shear s k m x) (s.basis i) = shearHom s k (m + m') x (s.basis i)
  rw [shearHom_basis, shearHom_basis, onePlus_shear]
  show Additive.ofMul ((shearHom s k m x (s.basis i)).toMul * _) = _
  rw [shearHom_basis, toMul_ofMul, mul_assoc, ← zpow_add, add_mul]

/-- The shear with exponent `0` is the identity. -/
theorem shear_zero (s : LatticeSeed I Λ) (k : I) (x : PosPt Λ) : shear s k 0 x = x := by
  apply Subtype.ext
  apply AddMonoidHom.toIntLinearMap_injective
  refine s.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  show shearHom s k 0 x (s.basis i) = x.1 (s.basis i)
  rw [shearHom_basis]; simp

/-- The X-mutation of a positive point is the shear with `m = -1`, read in the coordinates of
`s`. -/
theorem xMutation_eq_shear (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (x : PosPt Λ)
    (hu : IsUnit (1 + ((x.1 (s.basis k)).toMul : ℚ))) :
    s.xMutation k hk x.1 hu = (shear s k (-1) x).1 := by
  have hU : hu.unit = onePlus s k x := Units.ext (by simp [onePlus])
  apply AddMonoidHom.toIntLinearMap_injective
  refine (s.mutate k hk).basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap]
  rw [xMutation_basis, hU]
  show _ = shearHom s k (-1) x ((s.mutate k hk).basis i)
  simp only [mutate, Module.Basis.map_apply, mutationAut_basis]
  by_cases hi : i = k
  · subst hi
    simp [shearHom_basis, shearExp]
  · simp only [hi, if_false, map_add, map_zsmul, shearHom_basis, shearExp]
    apply Additive.toMul.injective
    simp only [toMul_ofMul, toMul_add, toMul_zsmul]
    set n := ⌊s.toSeed.ε i k⌋
    set X := (x.1 (s.basis k)).toMul
    set U := onePlus s k x
    by_cases hn : 0 < n
    · rw [if_pos hn, max_eq_left hn.le]
      simp only [mul_zpow, inv_zpow', neg_neg, neg_one_mul, if_true, mul_zero,
        zpow_zero, mul_one]
      rw [mul_comm (X ^ n), mul_assoc]
    · rw [if_neg hn, max_eq_right (by omega)]
      simp

/-- The X-mutation `μ_k` as a permutation of the positive points. -/
def mutPerm (s : LatticeSeed I Λ) (k : I) : Equiv.Perm (PosPt Λ) where
  toFun := shear s k (-1)
  invFun := shear s k 1
  left_inv x := by rw [shear_shear]; simp [shear_zero]
  right_inv x := by rw [shear_shear]; simp [shear_zero]

/-- A seed isomorphism `s → t` as a permutation of the positive points, `x ↦ x ∘ φ⁻¹`. -/
def isoPerm {s t : LatticeSeed I Λ} (e : s.Iso t) : Equiv.Perm (PosPt Λ) where
  toFun x := ⟨x.1.comp (t.basis.equiv s.basis e.σ.symm).toLinearMap.toAddMonoidHom,
    fun v => x.2 _⟩
  invFun x := ⟨x.1.comp (t.basis.equiv s.basis e.σ.symm).symm.toLinearMap.toAddMonoidHom,
    fun v => x.2 _⟩
  left_inv x := Subtype.ext <| AddMonoidHom.ext fun v => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  right_inv x := Subtype.ext <| AddMonoidHom.ext fun v => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

/-- An elementary transformation as a permutation of the positive points. -/
def stepPerm {s t : LatticeSeed I Λ} : s.ClusterStep t → Equiv.Perm (PosPt Λ)
  | .mutate k _ => mutPerm s k
  | .iso e => isoPerm e

/-- On a positive point, the X-map of an elementary transformation is defined and is its
permutation. -/
theorem xMap_stepPerm {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (x : PosPt Λ) :
    ClusterStep.xMap ℚ e x.1 = some (stepPerm e x).1 := by
  cases e with
  | mutate k hk =>
    have hu : IsUnit (1 + ((x.1 (s.basis k)).toMul : ℚ)) :=
      isUnit_iff_ne_zero.2 (by linarith [x.2 (s.basis k)])
    simp only [ClusterStep.xMap, dif_pos hu, stepPerm, Option.some.injEq]
    exact xMutation_eq_shear s k hk x hu
  | iso e => rfl

/-- A loop of the one-object category read as a permutation. -/
def permOf {M : Type} [Monoid M] (f : CategoryTheory.SingleObj.star M ⟶
    CategoryTheory.SingleObj.star M) : M := f

/-- The elementary transformations as a prefunctor to the permutations of positive points. -/
def posPrefunctor : LatticeSeed I Λ ⥤q CategoryTheory.SingleObj (Equiv.Perm (PosPt Λ)) where
  obj _ := CategoryTheory.SingleObj.star _
  map e := stepPerm e

/-- On a positive point, the X-map of a transformation is defined and is the permutation given
by the lift of `posPrefunctor`. -/
theorem toriMap_posPrefunctor {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (x : PosPt Λ) :
    (c.toriMap ℚ).1 x.1 = some ((permOf ((Quiver.FreeGroupoid.lift posPrefunctor).map
      (CategoryTheory.composePath ((Quiver.FreeGroupoid.of _).mapPath c)))) x).1 := by
  induction c with
  | nil =>
    rw [Prefunctor.mapPath_nil, CategoryTheory.composePath_nil,
      (Quiver.FreeGroupoid.lift posPrefunctor).map_id]
    rfl
  | cons c e ih =>
    rw [Prefunctor.mapPath_cons, CategoryTheory.composePath_cons,
      CategoryTheory.Functor.map_comp, CategoryTheory.SingleObj.comp_as_mul]
    have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec posPrefunctor) e
    rw [Quiver.homOfEq_rfl] at h
    rw [show (Quiver.FreeGroupoid.lift posPrefunctor).map ((Quiver.FreeGroupoid.of _).map e) =
      posPrefunctor.map e from h]
    simp only [ClusterTransformation.toriMap, ih, Option.bind_some]
    exact xMap_stepPerm e _

open CategoryTheory in
/-- The action of `G` on positive points: a functor `G → Perm(positive points)`; trivial loops act
as the identity. -/
noncomputable def posFunctor :
    ClusterModularGroupoid I Λ ⥤ CategoryTheory.SingleObj (Equiv.Perm (PosPt Λ)) :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift posPrefunctor) (by
    rintro _ _ _ _ ⟨c, h⟩
    rw [(Quiver.FreeGroupoid.lift posPrefunctor).map_id]
    refine Equiv.ext fun x => Subtype.ext ?_
    have := (h ℚ).1 _ _ (toriMap_posPrefunctor c x)
    exact this)

end Positive

open CategoryTheory in
/-- The class in `G` of a seed cluster transformation. -/
noncomputable def cls {s t : LatticeSeed (Fin 2) (Fin 2 → ℤ)} (c : s.ClusterTransformation t) :
    (⟨⟨s⟩⟩ : ClusterModularGroupoid (Fin 2) (Fin 2 → ℤ)) ⟶ ⟨⟨t⟩⟩ :=
  (Quotient.functor TrivialHomRel).map (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

open CategoryTheory in
/-- The class of a composite is the composite of the classes. -/
theorem cls_comp {s t u : LatticeSeed (Fin 2) (Fin 2 → ℤ)} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) : cls (c.comp d) = cls c ≫ cls d := by
  unfold cls
  rw [Prefunctor.mapPath_comp]
  erw [CategoryTheory.composePath_comp]
  exact (Quotient.functor _).map_comp _ _

open CategoryTheory in
/-- The class of the empty path is the identity. -/
theorem cls_nil (s : LatticeSeed (Fin 2) (Fin 2 → ℤ)) :
    cls (Quiver.Path.nil : s.ClusterTransformation s) = 𝟙 _ := by
  exact (Quotient.functor _).map_id _

open CategoryTheory in
/-- For `n = 1, 2, 3, 4` the class of `μⁿ` in `G` is not the identity: the action of `G` on
positive `ℚ`-points (`posFunctor`) moves `X = (1, 1)`. -/
theorem cls_a2LoopPow_ne (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) : cls (a2LoopPow n) ≠ 𝟙 _ := by
  intro h
  obtain ⟨y, hy, hne⟩ := a2LoopPow_moves n h1 h4
  have hF := congrArg (posFunctor (I := Fin 2) (Λ := Fin 2 → ℤ)).map h
  rw [posFunctor.map_id] at hF
  let x0 : PosPt (Fin 2 → ℤ) := ⟨0, fun v => by simp⟩
  have ht := toriMap_posPrefunctor (a2LoopPow n) x0
  have hP : permOf ((Quiver.FreeGroupoid.lift posPrefunctor).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath (a2LoopPow n)))) = 1 := hF
  rw [hP] at ht
  rw [hy] at ht
  exact hne (Option.some.inj ht)

open CategoryTheory in
/-- The class of `μ⁵` (as `μ⁴ μ`) is the identity. -/
theorem cls_a2LoopPow_five : cls (a2LoopPow 5) = 𝟙 _ := by
  have h := a2Loop5_class_eq_id
  change cls a2Loop5 = 𝟙 _ at h
  rw [← h]
  simp only [a2LoopPow, a2Loop5, cls_comp, cls_nil, Category.id_comp, Category.assoc]

/-- The element `μ = σ₁₂ ∘ μ₁` of the cluster modular group `Γ_{A₂}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, Corollary 2.18. -/
noncomputable def a2Mu : a2.ClusterModularGroup :=
  (CategoryTheory.Groupoid.isoEquivHom _ _).symm (cls a2Loop)

open CategoryTheory in
/-- The `n`-th power of `μ` in `Γ_{A₂}` is the class of the path `μⁿ`. -/
theorem a2Mu_pow_hom (n : ℕ) : (a2Mu ^ n).hom = cls (a2LoopPow n) := by
  induction n with
  | zero => rw [pow_zero]; exact (cls_nil a2).symm
  | succ n ih =>
    rw [pow_succ', CategoryTheory.Aut.Aut_mul_def]
    show (a2Mu ^ n).hom ≫ a2Mu.hom = cls ((a2LoopPow n).comp a2Loop)
    rw [ih, cls_comp]
    rfl

/-- First theorem at the group level (Corollary 2.18, first half): `μ = σ₁₂ ∘ μ₁` has order
exactly five in the cluster modular group `Γ_{A₂}`. -/
theorem orderOf_a2Mu : orderOf a2Mu = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine orderOf_eq_prime (CategoryTheory.Iso.ext ?_) fun h => ?_
  · rw [a2Mu_pow_hom, cls_a2LoopPow_five]; rfl
  · have := a2Mu_pow_hom 1
    rw [pow_one, h] at this
    exact cls_a2LoopPow_ne 1 le_rfl (by norm_num) (this.symm.trans rfl)

end ModularGroupTerms

noncomputable section

open CategoryTheory ClusterEnsemble ClusterEnsemble.LatticeSeed ClusterEnsemble.LatticeSeed.Sanity

namespace FockGoncharovModularGroupRouteModels

/-- Mutation at `0` negates `e₀` and fixes `e₁`, so `(e'₀, e'₁) = -1 = (e₁, e₀)` and `σ` preserves
the form. Here the mutated index `i = 0` has `ε₀₁ = +1`, the mirror of the orientation
`ε_ij = -1` of Proposition 1.8; the source's orientation is `a2Swap10`.
This is the seed isomorphism `σ₀₁` from the mutated seed `μ₀(A₂)` back to `A₂`, swapping the two
basis vectors, as used for the `A₂` example of the source.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, p. 9. -/
def a2Swap : LatticeSeed.Iso (a2.mutate 0 a2_hk) a2 := a2MutSwap

/-- The cluster transformation `σ₀₁ ∘ μ₀ : A₂ → A₂`: the mutation `μ₀`, then `a2Swap`. -/
def a2Swap_step : a2.ClusterTransformation a2 :=
  (Quiver.Path.nil.cons (ClusterStep.mutate 0 a2_hk : a2 ⟶ a2.mutate 0 a2_hk)).cons
    (ClusterStep.iso a2Swap : a2.mutate 0 a2_hk ⟶ a2)

/-- On the `A₂` seed `ε₁₀ = -1`. -/
theorem a2_ε10 : a2.toSeed.ε 1 0 = -1 := by
  simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]

/-- On the `A₂` seed `ε₀₁ = 1`. -/
theorem a2_ε01 : a2.toSeed.ε 0 1 = 1 := by
  simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]

/-- The X-map of `σ₀₁ ∘ μ₀ : A₂ → A₂`, where defined, is `(X₀, X₁) ↦ (X₁ (1 + X₀), X₀⁻¹)`:
the unit `u = 1 + X₀` is the one at which `μ₀` is defined. -/
theorem stepX_spec {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (a2Swap_step.toriMap K).1 x = some y) : ∃ u : Kˣ,
      (u : K) = 1 + ((x (a2.basis 0)).toMul : K) ∧
      (y (a2.basis 0)).toMul = (x (a2.basis 1)).toMul * u ∧
      (y (a2.basis 1)).toMul = (x (a2.basis 0)).toMul⁻¹ := by
  simp only [a2Swap_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, h1.unit_spec, ?_, ?_⟩
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap.σ.symm 0 = 1 := rfl
    rw [this, xMutation_basis, a2_ε10]
    norm_num
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap.σ.symm 1 = 0 := rfl
    rw [this, xMutation_basis]
    simp

/-- On the `A₂` seed the exchange exponents at `k = 0` are `ε₀₀ = 0`, `ε₀₁ = 1`. -/
theorem a2_exch (j : Fin 2) : a2.toSeed.exchangeExponent 0 (Seed.integral_row a2_hk) j = if j = 1 then 1 else 0 := by
  have h := a2.toSeed.exchangeExponent_cast 0 (Seed.integral_row a2_hk) j
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · have : a2.toSeed.ε 0 0 = 0 := by simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]
    simp only [this] at h; simp only [if_neg (by decide : (0 : Fin 2) ≠ 1)]; exact_mod_cast h
  · simp only [a2_ε01] at h; simp only [if_pos]; exact_mod_cast h

/-- The A-map of `σ₀₁ ∘ μ₀ : A₂ → A₂`, where defined, is `(A₀, A₁) ↦ (A₁, A₀⁻¹ (A₁ + 1))`:
the unit `u = A₁ + 1` is `A₀⁺ + A₀⁻` at which `μ₀` is defined. -/
theorem stepA_spec {K : Type} [CommRing K] (a b : a2.quasidualLattice →+ Additive Kˣ)
    (h : (a2Swap_step.toriMap K).2 a = some b) : ∃ u : Kˣ,
      (u : K) = ((a (a2.quasidualBasis 1)).toMul : K) + 1 ∧
      (b (a2.quasidualBasis 0)).toMul = (a (a2.quasidualBasis 1)).toMul ∧
      (b (a2.quasidualBasis 1)).toMul = (a (a2.quasidualBasis 0)).toMul⁻¹ * u := by
  simp only [a2Swap_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, ?_, ?_, ?_⟩
  · rw [h1.unit_spec]
    simp [Seed.aPlus, Seed.aMinus, a2_exch]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap.σ.symm 0 = 1 := rfl
    rw [this, aMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap.σ.symm 1 = 0 := rfl
    rw [this, aMutation_basis]
    simp

/-- Five iterates of `(X₀, X₁) ↦ (X₁ u, X₀⁻¹)`, `u = 1 + X₀`, return to `(X₀, X₁)` over any
commutative ring, whenever every `u` is a unit. -/
theorem pentX_alg {K : Type} [CommRing K] (x y u1 u2 u3 u4 u5 : Kˣ)
    (hu1 : (u1 : K) = 1 + x) (hu2 : (u2 : K) = 1 + ((y * u1 : Kˣ) : K))
    (hu3 : (u3 : K) = 1 + ((x⁻¹ * u2 : Kˣ) : K))
    (hu4 : (u4 : K) = 1 + (((y * u1)⁻¹ * u3 : Kˣ) : K))
    (hu5 : (u5 : K) = 1 + (((x⁻¹ * u2)⁻¹ * u4 : Kˣ) : K)) :
    ((y * u1)⁻¹ * u3)⁻¹ * u5 = x ∧ ((x⁻¹ * u2)⁻¹ * u4)⁻¹ = y := by
  simp only [mul_inv_rev, inv_inv, Units.val_mul] at hu2 hu3 hu4 hu5
  have ex : (x : K) * ↑x⁻¹ = 1 := Units.mul_inv x
  have ey : (y : K) * ↑y⁻¹ = 1 := Units.mul_inv y
  have e1 : (↑u1⁻¹ : K) * u1 = 1 := Units.inv_mul u1
  have e2 : (↑u2⁻¹ : K) * u2 = 1 := Units.inv_mul u2
  have hA : (x : K) * u3 = u1 * (1 + y) := by
    linear_combination x * hu3 + u2 * ex + hu2 - hu1
  have hB : x * u4 = y⁻¹ * u2 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination x * hu4 + ↑y⁻¹ * ↑u1⁻¹ * hA + ↑y⁻¹ * (1 + y) * e1 - ↑y⁻¹ * hu2 +
      (1 - u1) * ey - hu1
  have hB' : ((x : K) * u4) = ↑y⁻¹ * u2 := by rw [← Units.val_mul, hB, Units.val_mul]
  have hC : (y : K) * u5 = y + 1 := by
    linear_combination y * hu5 + y * ↑u2⁻¹ * hB' + y * ↑y⁻¹ * e2 + ey
  have key : y * u1 * u5 = x * u3 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination u1 * hC - hA
  have hB2 : u4 = x⁻¹ * (y⁻¹ * u2) := eq_inv_mul_of_mul_eq hB
  constructor
  · calc ((y * u1)⁻¹ * u3)⁻¹ * u5 = u3⁻¹ * (y * u1 * u5) := by group
      _ = u3⁻¹ * (x * u3) := by rw [key]
      _ = x := by rw [mul_comm x, inv_mul_cancel_left]
  · rw [hB2]; simp [mul_comm, mul_assoc, mul_left_comm]

/-- Five iterates of `(A₀, A₁) ↦ (A₁, A₀⁻¹ u)`, `u = A₁ + 1`, return to `(A₀, A₁)` over any
commutative ring, whenever every `u` is a unit. -/
theorem pentA_alg {K : Type} [CommRing K] (a b u1 u2 u3 u4 u5 : Kˣ)
    (hu1 : (u1 : K) = b + 1) (hu2 : (u2 : K) = ((a⁻¹ * u1 : Kˣ) : K) + 1)
    (hu3 : (u3 : K) = ((b⁻¹ * u2 : Kˣ) : K) + 1)
    (hu4 : (u4 : K) = (((a⁻¹ * u1)⁻¹ * u3 : Kˣ) : K) + 1)
    (hu5 : (u5 : K) = (((b⁻¹ * u2)⁻¹ * u4 : Kˣ) : K) + 1) :
    (b⁻¹ * u2)⁻¹ * u4 = a ∧ ((a⁻¹ * u1)⁻¹ * u3)⁻¹ * u5 = b := by
  simp only [mul_inv_rev, inv_inv, Units.val_mul] at hu2 hu3 hu4 hu5
  have ea : (a : K) * ↑a⁻¹ = 1 := Units.mul_inv a
  have eb : (b : K) * ↑b⁻¹ = 1 := Units.mul_inv b
  have e1 : (↑u1⁻¹ : K) * u1 = 1 := Units.inv_mul u1
  have e2 : (↑u2⁻¹ : K) * u2 = 1 := Units.inv_mul u2
  have hE : (a : K) * u2 = 1 + a + b := by
    linear_combination a * hu2 + u1 * ea + hu1
  have hF : (a : K) * b * u3 = u1 * (1 + a) := by
    linear_combination a * b * hu3 + a * u2 * eb + hE - (1 + a) * hu1
  have hD : b * u4 = a * u2 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination b * hu4 + ↑u1⁻¹ * hF + (1 + a) * e1 - hE
  have hD' : (b : K) * u4 = a * u2 := by rw [← Units.val_mul, hD, Units.val_mul]
  have hG : (u5 : K) = a + 1 := by
    linear_combination hu5 + ↑u2⁻¹ * hD' + a * e2
  have key : u1 * u5 = a * b * u3 := Units.ext <| by
    simp only [Units.val_mul]
    linear_combination u1 * hG - hF
  rw [eq_inv_mul_of_mul_eq hD, eq_inv_mul_of_mul_eq key]
  constructor <;> simp [mul_comm, mul_assoc, mul_left_comm]

/-- The X-map of `c` followed by `σ₀₁ ∘ μ₀` is the X-map of `c`, then that of `σ₀₁ ∘ μ₀`. -/
theorem toriMap_comp_a2Swap_step {K : Type} [CommRing K] (c : a2.ClusterTransformation a2) :
    (ClusterTransformation.toriMap K (c.comp a2Swap_step)).1 =
      fun x => ((c.toriMap K).1 x).bind (a2Swap_step.toriMap K).1 := by
  funext x
  simp only [a2Swap_step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

/-- The A-map of `c` followed by `σ₀₁ ∘ μ₀` is the A-map of `c`, then that of `σ₀₁ ∘ μ₀`. -/
theorem toriMap_comp_a2Swap_step_snd {K : Type} [CommRing K] (c : a2.ClusterTransformation a2) :
    (ClusterTransformation.toriMap K (c.comp a2Swap_step)).2 =
      fun x => ((c.toriMap K).2 x).bind (a2Swap_step.toriMap K).2 := by
  funext x
  simp only [a2Swap_step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

/-- The mirror pentagon `(σ₀₁ ∘ μ₀)⁵ : A₂ → A₂`, with the mutated index at `ε₀₁ = +1`. -/
def a2Swap_pentagon : a2.ClusterTransformation a2 :=
  ((((a2Swap_step.comp a2Swap_step).comp a2Swap_step).comp a2Swap_step).comp a2Swap_step)

/-- A `K`-point of the `A₂` X-torus is determined by its coordinates `X₀`, `X₁`. -/
theorem xPoint_ext {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h0 : (y (a2.basis 0)).toMul = (x (a2.basis 0)).toMul)
    (h1 : (y (a2.basis 1)).toMul = (x (a2.basis 1)).toMul) : y = x := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine a2.basis.ext fun i => ?_
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · exact h0
  · exact h1

/-- A `K`-point of the `A₂` A-torus is determined by its coordinates `A₀`, `A₁`. -/
theorem aPoint_ext {K : Type} [CommRing K] (x y : a2.quasidualLattice →+ Additive Kˣ)
    (h0 : (y (a2.quasidualBasis 0)).toMul = (x (a2.quasidualBasis 0)).toMul)
    (h1 : (y (a2.quasidualBasis 1)).toMul = (x (a2.quasidualBasis 1)).toMul) : y = x := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine a2.quasidualBasis.ext fun i => ?_
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · exact h0
  · exact h1

/-- The mirror pentagon at `a2Swap`: `(σ₀₁ ∘ μ₀)⁵ : A₂ → A₂`, in which the mutated index has
`ε₀₁ = +1`, is a trivial cluster transformation: over every commutative ring its X-map and its
A-map fix every point at which they are defined. This is not the orientation `ε_ij = -1` that
Proposition 1.8 assumes; that case is `a2Swap10_first_pentagon_isTrivial`. -/
theorem a2Swap_pentagon_isTrivial : a2Swap_pentagon.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · rw [a2Swap_pentagon, toriMap_comp_a2Swap_step, toriMap_comp_a2Swap_step,
      toriMap_comp_a2Swap_step, toriMap_comp_a2Swap_step] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := stepX_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := stepX_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := stepX_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := stepX_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := stepX_spec _ _ h5
    obtain ⟨k0, k1⟩ := pentX_alg (x (a2.basis 0)).toMul (x (a2.basis 1)).toMul u1 u2 u3 u4 u5 hu1
      (by rw [hu2, h10]) (by rw [hu3, h20, h11]) (by rw [hu4, h30, h21, h10])
      (by rw [hu5, h40, h31, h20, h11])
    refine xPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [h51, h40, h31, h20, h11]; exact k1
  · rw [a2Swap_pentagon, toriMap_comp_a2Swap_step_snd, toriMap_comp_a2Swap_step_snd,
      toriMap_comp_a2Swap_step_snd, toriMap_comp_a2Swap_step_snd] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := stepA_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := stepA_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := stepA_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := stepA_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := stepA_spec _ _ h5
    obtain ⟨k0, k1⟩ := pentA_alg (a (a2.quasidualBasis 0)).toMul (a (a2.quasidualBasis 1)).toMul
      u1 u2 u3 u4 u5 hu1 (by rw [hu2, h11]) (by rw [hu3, h21, h10])
      (by rw [hu4, h31, h20, h11]) (by rw [hu5, h41, h30, h21, h10])
    refine aPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [h51, h40, h31, h20, h11]; exact k1

/-- Separation: one step `σ₀₁ ∘ μ₀` is not trivial; at the `ℚ`-point `(X₀, X₁) = (2, 3)` it is
defined and gives `X₁ = 1/2 ≠ 3`. So the period `5` is not `1`. -/
theorem a2Swap_sep_step_not_isTrivial : ¬ a2Swap_step.IsTrivial := by
  intro h
  have hb : a2.basis = Pi.basisFun ℤ (Fin 2) := rfl
  have hu : IsUnit (1 + ((a2Pt qTwo qThree (a2.basis 0)).toMul : ℚ)) :=
    isUnit_iff_ne_zero.2 (by simp [hb]; norm_num)
  cases hv : (a2Swap_step.toriMap ℚ).1 (a2Pt qTwo qThree) with
  | none =>
    simp only [a2Swap_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap,
      dif_pos hu] at hv
    simp at hv
  | some y =>
    obtain ⟨u, -, -, h1⟩ := stepX_spec _ _ hv
    rw [(h ℚ).1 _ _ hv] at h1
    have := congrArg (fun v : ℚˣ => (v : ℚ)) h1
    simp [hb] at this
    norm_num at this

/-- Separation: the permutation of `a2Swap` is not the identity. -/
theorem a2Swap_sep_sigma_ne_one : a2Swap.σ ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp [a2Swap, a2MutSwap] at this

/-- On `μ₀(A₂)` the form on the mutated basis is `[[0, -1], [1, 0]]`. -/
theorem a2Mut_form (a b : Fin 2) :
    (a2.mutate 0 a2_hk).form ((a2.mutate 0 a2_hk).basis a) ((a2.mutate 0 a2_hk).basis b) =
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) a b := by
  obtain ⟨h0, h1⟩ := a2Mut_basis
  have hf : (a2.mutate 0 a2_hk).form = a2.form := rfl
  fin_cases a <;> fin_cases b <;> simp [h0, h1, hf, a2_form]

/-- A permutation of `Fin 2` is `1` or `(0 1)`. -/
theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-- Separation: every seed isomorphism `μ₀(A₂) → A₂` has `σ = (0 1)`; the identity permutation
does not preserve the form, since `(e'₀, e'₁) = -1` but `(e₀, e₁) = 1`. -/
theorem a2Swap_sep_iso_mut_sigma (e : LatticeSeed.Iso (a2.mutate 0 a2_hk) a2) :
    e.σ = Equiv.swap 0 1 := by
  rcases perm_fin_two e.σ with h | h
  · have := e.form_eq 0 1
    rw [h, a2_form, a2Mut_form] at this
    simp at this
    norm_num at this
  · exact h

/-- Separation: every seed isomorphism `A₂ → A₂` has `σ = 1`, so `a2Swap` is not a
self-isomorphism of a seed in disguise: `(0 1)` would send `(e₀, e₁) = 1` to `(e₁, e₀) = -1`. -/
theorem a2Swap_sep_iso_self_sigma (e : LatticeSeed.Iso a2 a2) : e.σ = 1 := by
  rcases perm_fin_two e.σ with h | h
  · exact h
  · have := e.form_eq 0 1
    rw [h, a2_form, a2_form] at this
    simp at this
    norm_num at this

/-- Separation: the X-map of `a2Swap` is not the identity; it sends the `ℚ`-point `(2, 3)` of
`ℤ²` to `(3, 1/2)`. -/
theorem a2Swap_sep_xMap :
    ClusterStep.xMap ℚ (ClusterStep.iso a2Swap) (a2Pt qTwo qThree) = some (a2Pt qThree qTwo⁻¹) :=
  xMap_a2MutSwap

theorem a2_hk1 : (1 : Fin 2) ∉ a2.frozen := fun h => h

/-- The seed isomorphism `σ₁₀ : μ₁(A₂) → A₂` of the `A₂` seed (`I = Fin 2`, `Λ = ℤ²`,
`ε = [[0, 1], [-1, 0]]`, `d = (1, 1)`, `I₀ = ∅`): the transposition `σ = (0 1)`. Here the mutated
index is `i = 1` and `j = 0`, so `ε_ij = ε₁₀ = -1 = -ε₀₁`, the hypothesis of Proposition 1.8 at
`p = 1`. Mutation at `1` sends `e₁ ↦ -e₁` and `e₀ ↦ e₀ + e₁`, so `(e'₀, e'₁) = -1 = (e₁, e₀)` and
`σ` preserves the form; composed with `μ₁` it is the generator `σ_ij ∘ μ_i` of the pentagon.
See more: fock-goncharov-cluster-ensembles, §1.2, printed p. 9, where the seed isomorphism `σ_ij`
is introduced.
See more: fock-goncharov-cluster-ensembles, §1.2, Proposition 1.8, printed p. 9, which asserts that
a power of `σ_ij ∘ μ_i` is a trivial cluster transformation. -/
def a2Swap10 : LatticeSeed.Iso (a2.mutate 1 a2_hk1) a2 where
  σ := Equiv.swap 0 1
  frozen_iff _ := Iff.rfl
  d_eq a := by fin_cases a <;> rfl
  form_eq a b := by
    have he : a2.toSeed.ε 0 1 = 1 := a2_ε01
    fin_cases a <;> fin_cases b <;> simp [mutate, a2_form, he]

/-- The cluster transformation `σ₁₀ ∘ μ₁ : A₂ → A₂`: the mutation `μ₁`, then `a2Swap10`. -/
def a2Swap10_step : a2.ClusterTransformation a2 :=
  (Quiver.Path.nil.cons (ClusterStep.mutate 1 a2_hk1 : a2 ⟶ a2.mutate 1 a2_hk1)).cons
    (ClusterStep.iso a2Swap10 : a2.mutate 1 a2_hk1 ⟶ a2)

/-- The X-map of `σ₁₀ ∘ μ₁ : A₂ → A₂`, where defined, is `(X₀, X₁) ↦ (X₁⁻¹, X₀ X₁ (1 + X₁)⁻¹)`;
written with `v = X₁⁻¹ + 1`, the new `X₁⁻¹` is `X₀⁻¹ v`. -/
theorem step10X_spec {K : Type} [CommRing K] (x y : (Fin 2 → ℤ) →+ Additive Kˣ)
    (h : (a2Swap10_step.toriMap K).1 x = some y) : ∃ v : Kˣ,
      (v : K) = ((x (a2.basis 1)).toMul⁻¹ : Kˣ) + 1 ∧
      (y (a2.basis 0)).toMul = (x (a2.basis 1)).toMul⁻¹ ∧
      (y (a2.basis 1)).toMul⁻¹ = (x (a2.basis 0)).toMul⁻¹ * v := by
  simp only [a2Swap10_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  refine ⟨(x (a2.basis 1)).toMul⁻¹ * h1.unit, ?_, ?_, ?_⟩
  · rw [Units.val_mul, h1.unit_spec, mul_add, mul_one, Units.inv_mul, add_comm]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap10.σ.symm 0 = 1 := rfl
    rw [this, xMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap10.σ.symm 1 = 0 := rfl
    rw [this, xMutation_basis, a2_ε01]
    simp [mul_comm]

/-- On the `A₂` seed the exchange exponents at `k = 1` are `ε₁₀ = -1`, `ε₁₁ = 0`. -/
theorem a2_exch1 (j : Fin 2) :
    a2.toSeed.exchangeExponent 1 (Seed.integral_row a2_hk1) j = if j = 0 then -1 else 0 := by
  have h := a2.toSeed.exchangeExponent_cast 1 (Seed.integral_row a2_hk1) j
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · simp only [a2_ε10] at h; simp only [if_pos]; exact_mod_cast h
  · have : a2.toSeed.ε 1 1 = 0 := by simp [LatticeSeed.toSeed, a2Seed, Seed.toLatticeSeed]
    simp only [this] at h; simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)]; exact_mod_cast h

/-- The A-map of `σ₁₀ ∘ μ₁ : A₂ → A₂`, where defined, is `(A₀, A₁) ↦ (A₁⁻¹ (A₀ + 1), A₀)`:
the unit `u = A₀ + 1` is `A₁⁺ + A₁⁻` at which `μ₁` is defined. -/
theorem step10A_spec {K : Type} [CommRing K] (a b : a2.quasidualLattice →+ Additive Kˣ)
    (h : (a2Swap10_step.toriMap K).2 a = some b) : ∃ u : Kˣ,
      (u : K) = ((a (a2.quasidualBasis 0)).toMul : K) + 1 ∧
      (b (a2.quasidualBasis 0)).toMul = (a (a2.quasidualBasis 1)).toMul⁻¹ * u ∧
      (b (a2.quasidualBasis 1)).toMul = (a (a2.quasidualBasis 0)).toMul := by
  simp only [a2Swap10_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.aMap, Option.some.injEq] at h
  subst h
  refine ⟨h1.unit, ?_, ?_, ?_⟩
  · rw [h1.unit_spec]
    simp [Seed.aPlus, Seed.aMinus, a2_exch1, add_comm]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap10.σ.symm 0 = 1 := rfl
    rw [this, aMutation_basis]
    simp
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply]
    have : a2Swap10.σ.symm 1 = 0 := rfl
    rw [this, aMutation_basis]
    simp

/-- The X-map of `c` followed by `σ₁₀ ∘ μ₁` is the X-map of `c`, then that of `σ₁₀ ∘ μ₁`. -/
theorem toriMap_comp_a2Swap10_step {K : Type} [CommRing K] (c : a2.ClusterTransformation a2) :
    (ClusterTransformation.toriMap K (c.comp a2Swap10_step)).1 =
      fun x => ((c.toriMap K).1 x).bind (a2Swap10_step.toriMap K).1 := by
  funext x
  simp only [a2Swap10_step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

/-- The A-map of `c` followed by `σ₁₀ ∘ μ₁` is the A-map of `c`, then that of `σ₁₀ ∘ μ₁`. -/
theorem toriMap_comp_a2Swap10_step_snd {K : Type} [CommRing K]
    (c : a2.ClusterTransformation a2) :
    (ClusterTransformation.toriMap K (c.comp a2Swap10_step)).2 =
      fun x => ((c.toriMap K).2 x).bind (a2Swap10_step.toriMap K).2 := by
  funext x
  simp only [a2Swap10_step, Quiver.Path.comp_cons, Quiver.Path.comp_nil,
    ClusterTransformation.toriMap, Option.bind_assoc, Option.bind_some]

/-- The pentagon `(σ₁₀ ∘ μ₁)⁵ : A₂ → A₂` of Proposition 1.8 (`p = 1`, `h + 2 = 5`). -/
def a2Swap10_pentagon : a2.ClusterTransformation a2 :=
  ((((a2Swap10_step.comp a2Swap10_step).comp a2Swap10_step).comp a2Swap10_step).comp
    a2Swap10_step)

/-- Proposition 1.8 at `a2Swap10` (`p = 1`, `h = 3`, `i = 1`, `j = 0`, `ε₁₀ = -ε₀₁ = -1`): the
pentagon `(σ₁₀ ∘ μ₁)⁵ : A₂ → A₂`, built from the seed isomorphism `a2Swap10`, is a trivial cluster
transformation: over every commutative ring its X-map and its A-map fix every point at which they
are defined. Both maps are five steps of the Lyness recurrence `L_{n+1} L_{n-1} = L_n + 1`, in
the coordinates `(X₀, X₁⁻¹)` and `(A₁, A₀)`.
See more: fock-goncharov-cluster-ensembles, §1.2, Proposition 1.8, printed p. 9, which asserts that
the composite `σ_ij ∘ μ_i`, iterated, is a trivial cluster transformation. -/
theorem a2Swap10_first_pentagon_isTrivial : a2Swap10_pentagon.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · rw [a2Swap10_pentagon, toriMap_comp_a2Swap10_step, toriMap_comp_a2Swap10_step,
      toriMap_comp_a2Swap10_step, toriMap_comp_a2Swap10_step] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := step10X_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := step10X_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := step10X_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := step10X_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := step10X_spec _ _ h5
    obtain ⟨k0, k1⟩ := pentA_alg (x (a2.basis 0)).toMul (x (a2.basis 1)).toMul⁻¹ u1 u2 u3 u4 u5
      hu1 (by rw [hu2, h11]) (by rw [hu3, h21, h10]) (by rw [hu4, h31, h20, h11])
      (by rw [hu5, h41, h30, h21, h10])
    refine xPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k0
    · rw [← inv_inj, h51, h40, h31, h20, h11]; exact k1
  · rw [a2Swap10_pentagon, toriMap_comp_a2Swap10_step_snd, toriMap_comp_a2Swap10_step_snd,
      toriMap_comp_a2Swap10_step_snd, toriMap_comp_a2Swap10_step_snd] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x4, ⟨x3, ⟨x2, ⟨x1, h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨u1, hu1, h10, h11⟩ := step10A_spec _ _ h1
    obtain ⟨u2, hu2, h20, h21⟩ := step10A_spec _ _ h2
    obtain ⟨u3, hu3, h30, h31⟩ := step10A_spec _ _ h3
    obtain ⟨u4, hu4, h40, h41⟩ := step10A_spec _ _ h4
    obtain ⟨u5, hu5, h50, h51⟩ := step10A_spec _ _ h5
    obtain ⟨k0, k1⟩ := pentA_alg (a (a2.quasidualBasis 1)).toMul (a (a2.quasidualBasis 0)).toMul
      u1 u2 u3 u4 u5 hu1 (by rw [hu2, h10]) (by rw [hu3, h20, h11])
      (by rw [hu4, h30, h21, h10]) (by rw [hu5, h40, h31, h20, h11])
    refine aPoint_ext _ _ ?_ ?_
    · rw [h50, h41, h30, h21, h10]; exact k1
    · rw [h51, h40, h31, h20, h11]; exact k0

/-- Separation: one step `σ₁₀ ∘ μ₁` is not trivial; at the `ℚ`-point `(X₀, X₁) = (2, 3)` it is
defined and gives `X₁ = X₀ X₁ / (1 + X₁) = 3/2 ≠ 3`. So the period `5` is not `1`. -/
theorem a2Swap10_sep_step_not_isTrivial : ¬ a2Swap10_step.IsTrivial := by
  intro h
  have hb : a2.basis = Pi.basisFun ℤ (Fin 2) := rfl
  have hu : IsUnit (1 + ((a2Pt qTwo qThree (a2.basis 1)).toMul : ℚ)) :=
    isUnit_iff_ne_zero.2 (by simp [hb]; norm_num)
  cases hv : (a2Swap10_step.toriMap ℚ).1 (a2Pt qTwo qThree) with
  | none =>
    simp only [a2Swap10_step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap,
      dif_pos hu] at hv
    simp at hv
  | some y =>
    obtain ⟨v, hv1, -, h1⟩ := step10X_spec _ _ hv
    rw [(h ℚ).1 _ _ hv] at h1
    have := congrArg (fun w : ℚˣ => (w : ℚ)) h1
    simp [hb] at this hv1
    rw [hv1] at this
    norm_num at this

/-- Separation: the permutation of `a2Swap10` is not the identity. -/
theorem a2Swap10_sep_sigma_ne_one : a2Swap10.σ ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp [a2Swap10] at this

/-- Separation: every seed isomorphism `μ₁(A₂) → A₂` has `σ = (0 1)`; the identity permutation
does not preserve the form, since `(e'₀, e'₁) = (e₀ + e₁, -e₁) = -1` but `(e₀, e₁) = 1`. So the
nearest degenerate choice `σ = 1` is not a seed isomorphism here. -/
theorem a2Swap10_sep_iso_sigma (e : LatticeSeed.Iso (a2.mutate 1 a2_hk1) a2) :
    e.σ = Equiv.swap 0 1 := by
  rcases perm_fin_two e.σ with h | h
  · have := e.form_eq 0 1
    rw [h] at this
    simp [mutate, a2_form, a2_ε01] at this
    norm_num at this
  · exact h

/-- On the lattice seed of a seed `s`, `(e_a, e_b) = ε_ab / d_b`. -/
theorem toLatticeSeed_form {J : Type} [Fintype J] [DecidableEq J] (s : Seed J) (a b : J) :
    s.toLatticeSeed.form (s.toLatticeSeed.basis a) (s.toLatticeSeed.basis b) = s.ε a b / s.d b := by
  simp [Seed.toLatticeSeed, Pi.single_apply]

/-- The `B₂` seed with one frozen vertex: `I = Fin 3`, `I₀ = {2}`, `ε₀₁ = -2`, `ε₁₀ = 1` and all
other `ε_ab = 0`, `d = (1, 2, 1)`. At `i = 0`, `j = 1` it satisfies `ε_ij = -2 ε_ji = -2`, the
hypothesis of Proposition 1.8 at `p = 2`. -/
def b2Seed : Seed (Fin 3) where
  frozen := {2}
  ε := !![0, -2, 0; 1, 0, 0; 0, 0, 0]
  ε_int i j _ := by fin_cases i <;> fin_cases j <;> simp <;> exact ⟨_, rfl⟩
  d := ![1, 2, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The seed `σ₀₁(μ₀(B₂))`: `μ₀` negates `ε_0b` and `ε_a0`, and `σ₀₁` relabels `0 ↔ 1`, so
`ε₀₁ = -1`, `ε₁₀ = 2`, `d = (2, 1, 1)`, `I₀ = {2}`. -/
def b2NextSeed : Seed (Fin 3) where
  frozen := {2}
  ε := !![0, -1, 0; 2, 0, 0; 0, 0, 0]
  ε_int i j _ := by fin_cases i <;> fin_cases j <;> simp <;> exact ⟨_, rfl⟩
  d := ![2, 1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of `B₂` with a frozen vertex, on `ℤ³`. -/
abbrev b2 : LatticeSeed (Fin 3) (Fin 3 → ℤ) := b2Seed.toLatticeSeed

/-- The lattice seed of `σ₀₁(μ₀(B₂))`, on `ℤ³`. -/
abbrev b2Next : LatticeSeed (Fin 3) (Fin 3 → ℤ) := b2NextSeed.toLatticeSeed

theorem b2_hk : (0 : Fin 3) ∉ b2.frozen := by
  simp [b2Seed, Seed.toLatticeSeed]

/-- On `μ₀(B₂)`: `e'₀ = -e₀`, `e'₁ = e₁ + e₀` (as `[ε₁₀]₊ = 1`), `e'₂ = e₂` (as `ε₂₀ = 0`). -/
theorem b2Mut_basis : (b2.mutate 0 b2_hk).basis 0 = -b2.basis 0 ∧
    (b2.mutate 0 b2_hk).basis 1 = b2.basis 1 + b2.basis 0 ∧
    (b2.mutate 0 b2_hk).basis 2 = b2.basis 2 := by
  have h1 : b2.toSeed.ε 1 0 = 1 := by
    simp [LatticeSeed.toSeed, toLatticeSeed_form, b2Seed]; rfl
  have h2 : b2.toSeed.ε 2 0 = 0 := by
    simp [LatticeSeed.toSeed, toLatticeSeed_form, b2Seed]
  refine ⟨by simp [mutate], by simp [mutate, h1], by simp [mutate, h2]⟩

/-- The transposition `(0 1)` of `Fin 3` fixes `2`. -/
theorem swap01_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

/-- A second instance of the source's `σ_ij`, in which every clause of `Iso` acts: the seed
isomorphism `σ₀₁ : μ₀(B₂) → σ₀₁(μ₀(B₂))` with `σ = (0 1)`, which carries `d = (1, 2, 1)` to
`d = (2, 1, 1)` and fixes the frozen vertex `2`. Mutation at `0` sends `e₀ ↦ -e₀`,
`e₁ ↦ e₁ + e₀` and fixes `e₂`.
See more: fock-goncharov-cluster-ensembles, §1.2, printed p. 9, where the seed isomorphism `σ_ij`
is introduced. -/
def b2Swap : LatticeSeed.Iso (b2.mutate 0 b2_hk) b2Next where
  σ := Equiv.swap 0 1
  frozen_iff a := by
    fin_cases a <;> simp [mutate, b2Seed, b2NextSeed, Seed.toLatticeSeed, swap01_two]
  d_eq a := by fin_cases a <;> rfl
  form_eq a b := by
    obtain ⟨h0, h1, h2⟩ := b2Mut_basis
    have hf : (b2.mutate 0 b2_hk).form = b2.form := rfl
    fin_cases a <;> fin_cases b <;>
      simp [h0, h1, h2, hf, swap01_two, toLatticeSeed_form, b2Seed, b2NextSeed]

/-- Separation at `b2Swap`, by `d_eq` alone: no seed isomorphism `μ₀(B₂) → σ₀₁(μ₀(B₂))` has
`σ = 1`, since `d₀ = 1` on `μ₀(B₂)` but `d₀ = 2` on `σ₀₁(μ₀(B₂))`. -/
theorem b2Swap_sep_d (e : LatticeSeed.Iso (b2.mutate 0 b2_hk) b2Next) : e.σ ≠ 1 := by
  intro h
  have := e.d_eq 0
  rw [h] at this
  exact absurd this (by decide)

/-- Separation at `b2Swap`, by `frozen_iff` alone: every seed isomorphism
`μ₀(B₂) → σ₀₁(μ₀(B₂))` fixes the frozen vertex `2`. -/
theorem b2Swap_sep_frozen (e : LatticeSeed.Iso (b2.mutate 0 b2_hk) b2Next) : e.σ 2 = 2 := by
  have h := e.frozen_iff 2
  simp only [mutate, b2Seed, b2NextSeed, Seed.toLatticeSeed, Set.mem_singleton_iff] at h
  exact h.2 trivial

/-- Separation at `b2Swap`: every seed isomorphism `μ₀(B₂) → σ₀₁(μ₀(B₂))` has `σ = (0 1)`; the
clause fixes `2` and the multiplier clause moves `0`. -/
theorem b2Swap_sep_iso_sigma (e : LatticeSeed.Iso (b2.mutate 0 b2_hk) b2Next) :
    e.σ = Equiv.swap 0 1 := by
  have h2 := b2Swap_sep_frozen e
  have h0 : e.σ 0 ≠ 0 := by
    intro h
    have := e.d_eq 0
    rw [h] at this
    exact absurd this (by decide)
  revert h2 h0
  generalize e.σ = σ
  revert σ
  decide

end FockGoncharovModularGroupRouteModels


namespace ClusterEnsemble.LatticeSeed.IsoSanity

/-- The rank-one seed whose only vertex is frozen. -/
abbrev rankOneFrozen : LatticeSeed Unit (Unit → ℤ) where
  basis := Pi.basisFun ℤ Unit
  frozen := Set.univ
  d := fun _ => 1
  d_pos := fun _ => one_pos
  gcd_d := fun _ => by simp
  form := 0
  form_skew := fun _ _ => by simp
  integral := fun _ _ _ => ⟨0, by simp⟩

/-- Non-instance: a seed isomorphism carries frozen vertices to frozen vertices, so the rank-one
seed is not isomorphic to the rank-one seed whose vertex is frozen, although the lattices, the
forms and the multipliers agree. -/
theorem isEmpty_iso_rankOne_rankOneFrozen : IsEmpty (rankOne.Iso rankOneFrozen) :=
  ⟨fun e => (e.frozen_iff ()).1 (Set.mem_univ _)⟩

/-- The seed on `ℤ²` with the zero form, no frozen vertex and multipliers `(1, m)`. -/
abbrev zeroFormSeed (m : ℤ) (hm : 0 < m) : LatticeSeed (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  frozen := ∅
  d := ![1, m]
  d_pos := fun i => by fin_cases i <;> simp [hm]
  gcd_d := fun _ => by
    rw [Finset.gcd_eq_gcd_image]
    simp [Fin.univ_succ]
  form := 0
  form_skew := fun _ _ => by simp
  integral := fun _ _ _ => ⟨0, by simp⟩

/-- Non-instance: a seed isomorphism preserves the multipliers, so the seeds on `ℤ²` with zero
form and multipliers `(1, 1)` and `(1, 2)` are not isomorphic, although the lattices, the forms
and the frozen sets agree. -/
theorem isEmpty_iso_zeroFormSeed_one_two :
    IsEmpty ((zeroFormSeed 1 one_pos).Iso (zeroFormSeed 2 two_pos)) :=
  ⟨fun e => by
    have h := e.d_eq (e.σ.symm 1)
    rw [Equiv.apply_symm_apply] at h
    have h1 : ∀ a : Fin 2, (zeroFormSeed 1 one_pos).d a = 1 := fun a => by fin_cases a <;> rfl
    rw [h1] at h
    exact absurd h (by decide)⟩

/-- No mutation starts at the rank-one seed whose vertex is frozen: every elementary step out of it
is a relabelling. -/
theorem clusterStep_rankOneFrozen_label {t : LatticeSeed Unit (Unit → ℤ)}
    (c : rankOneFrozen.ClusterStep t) : c.label = .inr 1 := by
  cases c with
  | mutate k hk => exact absurd (Set.mem_univ k) hk
  | iso e => exact congrArg Sum.inr (Subsingleton.elim e.σ 1)

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

omit [DecidableEq I] in
/-- Seed isomorphisms contain the identity relabelling of every seed. -/
theorem exists_iso_refl (s : LatticeSeed I Λ) : ∃ e : s.Iso s, e.σ = 1 :=
  ⟨⟨1, fun _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩

omit [DecidableEq I] in
/-- Seed isomorphisms can be inverted: the inverse relabelling is a seed isomorphism back. -/
theorem exists_iso_symm {s t : LatticeSeed I Λ} (e : s.Iso t) : ∃ f : t.Iso s, f.σ = e.σ.symm :=
  ⟨⟨e.σ.symm, fun a => by simpa using (e.frozen_iff (e.σ.symm a)).symm,
    fun a => by simpa using (e.d_eq (e.σ.symm a)).symm,
    fun a b => by simpa using (e.form_eq (e.σ.symm a) (e.σ.symm b)).symm⟩, rfl⟩

omit [DecidableEq I] in
/-- Seed isomorphisms compose: the composite relabelling is a seed isomorphism. -/
theorem exists_iso_trans {s t u : LatticeSeed I Λ} (e : s.Iso t) (f : t.Iso u) :
    ∃ g : s.Iso u, g.σ = e.σ.trans f.σ :=
  ⟨⟨e.σ.trans f.σ, fun a => (f.frozen_iff (e.σ a)).trans (e.frozen_iff a),
    fun a => (f.d_eq (e.σ a)).trans (e.d_eq a),
    fun a b => (f.form_eq (e.σ a) (e.σ b)).trans (e.form_eq a b)⟩, rfl⟩

omit [DecidableEq I] in
/-- A seed isomorphism preserves the exchange matrix: `ε'_{σ(a) σ(b)} = ε_{ab}`. -/
theorem iso_ε {s t : LatticeSeed I Λ} (e : s.Iso t) (a b : I) :
    t.toSeed.ε (e.σ a) (e.σ b) = s.toSeed.ε a b := by
  simp only [LatticeSeed.toSeed, Matrix.of_apply, e.form_eq, e.d_eq]

/-- The direction of an isomorphism step: an elementary step `s → t` labelled by a relabelling
`σ` (so not a mutation) carries the multipliers of `s` to those of `t` along `σ`,
`d'_{σ(a)} = d_a`. -/
theorem ClusterStep.d_of_label_inr {s t : LatticeSeed I Λ} (c : s.ClusterStep t)
    (σ : Equiv.Perm I) (h : c.label = .inr σ) (a : I) : t.d (σ a) = s.d a := by
  cases c with
  | mutate k hk => exact absurd h (by simp [ClusterStep.label])
  | iso e =>
    obtain rfl : e.σ = σ := Sum.inr.inj h
    exact e.d_eq a

/-- The direction of an isomorphism step: an elementary step `s → t` labelled by a relabelling
`σ` carries the form of `s` to that of `t` along `σ`, `(e'_{σ(a)}, e'_{σ(b)}) = (e_a, e_b)`. -/
theorem ClusterStep.form_of_label_inr {s t : LatticeSeed I Λ} (c : s.ClusterStep t)
    (σ : Equiv.Perm I) (h : c.label = .inr σ) (a b : I) :
    t.form (t.basis (σ a)) (t.basis (σ b)) = s.form (s.basis a) (s.basis b) := by
  cases c with
  | mutate k hk => exact absurd h (by simp [ClusterStep.label])
  | iso e =>
    obtain rfl : e.σ = σ := Sum.inr.inj h
    exact e.form_eq a b

/-- An elementary step labelled by a vertex `k` is the mutation at `k`: `k` is not frozen and
the step ends at `μ_k(s)`. -/
theorem ClusterStep.eq_mutate_of_label_inl {s t : LatticeSeed I Λ} (c : s.ClusterStep t) (k : I)
    (h : c.label = .inl k) : ∃ hk : k ∉ s.frozen, t = s.mutate k hk := by
  cases c with
  | mutate k' hk' =>
    obtain rfl : k' = k := Sum.inl.inj h
    exact ⟨hk', rfl⟩
  | iso e => exact absurd h (by simp [ClusterStep.label])

/-- Instance: the loop `μ μ` on the rank-one seed, closed up by the relabelling `σ = 1`, is one of
the relations imposed on the free groupoid, relating its class to the identity. -/
theorem trivialHomRel_mutate_mutate :
    TrivialHomRel (composePath ((Quiver.FreeGroupoid.of _).mapPath cMutMutIso)) (𝟙 _) :=
  TrivialHomRel.of _ isTrivial_mutate_mutate

/-- Every relation imposed on the free groupoid relates a loop to the identity of its base seed:
no relation holds between morphisms with distinct ends. -/
theorem TrivialHomRel.eq_of_rel {X Y : Quiver.FreeGroupoid (LatticeSeed I Λ)} {f g : X ⟶ Y}
    (h : TrivialHomRel f g) : X = Y := by
  cases h
  rfl

/-- Every relation imposed on the free groupoid has the identity on its right-hand side. -/
theorem TrivialHomRel.eq_id_of_rel {X : Quiver.FreeGroupoid (LatticeSeed I Λ)} {f g : X ⟶ X}
    (h : TrivialHomRel f g) : g = 𝟙 X := by
  cases h
  rfl

end ClusterEnsemble.LatticeSeed.IsoSanity

namespace ClusterEnsemble.LatticeSeed.ComponentSanity

open ClusterEnsemble.LatticeSeed.Sanity ClusterEnsemble.LatticeSeed.IsoSanity

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- A function on seeds that is constant along the elementary cluster transformations, as a
prefunctor from the quiver of seeds to the discrete groupoid on its values. -/
def invariantPrefunctor {α : Type} (f : LatticeSeed I Λ → α)
    (hf : ∀ s t : LatticeSeed I Λ, s.ClusterStep t → f s = f t) :
    LatticeSeed I Λ ⥤q Discrete α where
  obj s := ⟨f s⟩
  map e := eqToHom (congrArg Discrete.mk (hf _ _ e))

/-- A function on seeds that is constant along the elementary cluster transformations, as a
functor from the cluster modular groupoid to the discrete groupoid on its values. -/
def invariantFunctor {α : Type} (f : LatticeSeed I Λ → α)
    (hf : ∀ s t : LatticeSeed I Λ, s.ClusterStep t → f s = f t) :
    ClusterModularGroupoid I Λ ⥤ Discrete α :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift (invariantPrefunctor f hf))
    fun _ _ _ _ _ => Subsingleton.elim _ _

/-- A function on seeds that is constant along the elementary cluster transformations takes on
every object of the component `G_{|s|}` its value at `s`. -/
theorem eq_of_component {α : Type} (f : LatticeSeed I Λ → α)
    (hf : ∀ s t : LatticeSeed I Λ, s.ClusterStep t → f s = f t) (s : LatticeSeed I Λ)
    (x : ClusterModularGroupoid.Component s) : f x.obj.as.as = f s := by
  have hz : Zigzag x.obj (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) := Quotient.exact' x.property
  have key : ∀ a b : Discrete α, Zigzag a b → a.as = b.as := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      rcases h with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
      · exact ih.trans (Discrete.eq_of_hom g)
      · exact ih.trans (Discrete.eq_of_hom g).symm
  exact key _ _ (zigzag_obj_of_zigzag (invariantFunctor f hf) hz)

/-- The objects of the component `G_{|s|}` are exactly the seeds joined to `s` by a chain of
elementary cluster transformations (mutations and seed isomorphisms) and their inverses. -/
theorem exists_component_iff (s t : LatticeSeed I Λ) :
    (∃ x : ClusterModularGroupoid.Component s, (x.obj.as.as : LatticeSeed I Λ) = t) ↔
      Relation.EqvGen (fun a b : LatticeSeed I Λ => Nonempty (a.ClusterStep b)) s t := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (Quot.eqvGen_exact (eq_of_component
      (Quot.mk fun a b : LatticeSeed I Λ => Nonempty (a.ClusterStep b))
      (fun _ _ e => Quot.sound ⟨e⟩) s x)).symm
  · intro h
    have hz : ∀ a b : LatticeSeed I Λ,
        Relation.EqvGen (fun a b : LatticeSeed I Λ => Nonempty (a.ClusterStep b)) a b →
          Zigzag (⟨⟨a⟩⟩ : ClusterModularGroupoid I Λ) ⟨⟨b⟩⟩ := by
      intro a b h
      induction h with
      | rel a b e =>
        obtain ⟨e⟩ := e
        exact Zigzag.of_hom ((CategoryTheory.Quotient.functor _).map
          ((Quiver.FreeGroupoid.of _).map (e : a ⟶ b)))
      | refl a => exact Relation.ReflTransGen.refl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ⟨⟨⟨⟨t⟩⟩, Quotient.sound' (hz _ _ h).symm⟩, rfl⟩

/-- An elementary cluster transformation keeps the number of frozen indices: a mutation keeps the
frozen set and a seed isomorphism permutes it. -/
theorem ncard_frozen_eq_of_clusterStep (s t : LatticeSeed I Λ) (e : s.ClusterStep t) :
    s.frozen.ncard = t.frozen.ncard := by
  cases e with
  | mutate k hk => rfl
  | iso e =>
    have h : t.frozen = e.σ '' s.frozen := by
      ext b
      constructor
      · intro hb
        exact ⟨e.σ.symm b, (e.frozen_iff _).1 (by rwa [Equiv.apply_symm_apply]), by simp⟩
      · rintro ⟨a, ha, rfl⟩
        exact (e.frozen_iff a).2 ha
    rw [h, Set.ncard_image_of_injective _ e.σ.injective]

/-- The component `G_{|s|}` is not the whole groupoid: every seed in the component of `s` has as
many frozen indices as `s`. -/
theorem ncard_frozen_component (s : LatticeSeed I Λ) (x : ClusterModularGroupoid.Component s) :
    (x.obj.as.as : LatticeSeed I Λ).frozen.ncard = s.frozen.ncard :=
  eq_of_component (fun s => s.frozen.ncard) ncard_frozen_eq_of_clusterStep s x

/-- The frozen rank-one seed is no object of the component `G_{|i|}` of the rank-one seed `i`,
whose index is not frozen. -/
theorem rankOneFrozen_not_mem_component (x : ClusterModularGroupoid.Component rankOne) :
    (x.obj.as.as : LatticeSeed Unit (Unit → ℤ)) ≠ rankOneFrozen := fun h => by
  have := ncard_frozen_component rankOne x
  rw [h] at this
  simp at this

omit [DecidableEq I] in
/-- A seed is determined by its basis, frozen set, multipliers and form. -/
theorem eq_of_data {s t : LatticeSeed I Λ} (hb : s.basis = t.basis) (hf : s.frozen = t.frozen)
    (hd : s.d = t.d) (hF : s.form = t.form) : s = t := by
  obtain ⟨b1, f1, d1, _, _, F1, _, _⟩ := s
  obtain ⟨b2, f2, d2, _, _, F2, _, _⟩ := t
  obtain rfl : b1 = b2 := hb
  obtain rfl : f1 = f2 := hf
  obtain rfl : d1 = d2 := hd
  obtain rfl : F1 = F2 := hF
  rfl

/-- The seeds on `ℤ` without frozen index are the rank-one seed `i` and its mutation `μ(i)`: the
multiplier is `1`, the form vanishes and the basis vector is `1` or `-1`. -/
theorem eq_rankOne_or_eq_tMut (t : LatticeSeed Unit (Unit → ℤ)) (ht : t.frozen = ∅) :
    t = rankOne ∨ t = tMut := by
  have hd : t.d = fun _ => 1 := by
    funext u
    have h := t.gcd_d ⟨()⟩
    rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.gcd_singleton,
      Int.normalize_of_nonneg (t.d_pos ()).le] at h
    exact h
  have hF : t.form = 0 := by
    have h0 : t.form (t.basis ()) (t.basis ()) = 0 := by
      have := t.form_skew (t.basis ()) (t.basis ()); linarith
    exact t.basis.ext fun i => t.basis.ext fun j => h0
  have hb : t.basis () () = 1 ∨ t.basis () () = -1 := by
    have h := congrFun (t.basis.sum_repr fun _ => (1 : ℤ)) ()
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at h
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h))
  have hm : tMut.basis () = -rankOne.basis () := by
    simp only [mutate, Module.Basis.map_apply]
    exact (mutationAut_basis (s := rankOne) () ()).trans (if_pos rfl)
  rcases hb with hb | hb
  · exact Or.inl (eq_of_data (Module.Basis.eq_of_apply_eq fun i => funext fun j => by
      simpa using hb) ht hd hF)
  · exact Or.inr (eq_of_data (Module.Basis.eq_of_apply_eq fun i => funext fun j => by
      rw [hm]; simpa using hb) ht hd hF)

/-- The component `G_{|i|}` of the rank-one seed `i` has exactly two objects, `i` and `μ(i)`:
it is neither the one-object groupoid on `i` nor the whole groupoid of seeds on `ℤ`, which has
the frozen rank-one seed as a further object. -/
theorem natCard_component_rankOne : Nat.card (ClusterModularGroupoid.Component rankOne) = 2 := by
  have hmem : ∀ x : ClusterModularGroupoid.Component rankOne,
      (x.obj.as.as : LatticeSeed Unit (Unit → ℤ)) = rankOne ∨ x.obj.as.as = tMut := fun x =>
    eq_rankOne_or_eq_tMut _ ((Set.ncard_eq_zero (Set.toFinite _)).1
      ((ncard_frozen_component rankOne x).trans (by simp)))
  obtain ⟨y, hy⟩ := (exists_component_iff rankOne tMut).2
    (Relation.EqvGen.rel _ _ ⟨ClusterStep.mutate () hk⟩)
  refine Nat.card_eq_two_iff.2 ⟨⟨⟨⟨rankOne⟩⟩, rfl⟩, y, fun h => tMut_ne_rankOne ?_, ?_⟩
  · rw [← hy, ← h]
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases hmem x with hx | hx
    · exact Or.inl (ObjectProperty.FullSubcategory.ext (congrArg (fun v => (⟨⟨v⟩⟩ :
        ClusterModularGroupoid Unit (Unit → ℤ))) hx))
    · exact Or.inr (ObjectProperty.FullSubcategory.ext (congrArg (fun v => (⟨⟨v⟩⟩ :
        ClusterModularGroupoid Unit (Unit → ℤ))) (hx.trans hy.symm)))

/-- The basis after two mutations at `k`: `e_k'' = e_k` and `e_i'' = e_i + ε_{ik} e_k` for
`i ≠ k`. -/
theorem mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    ((s.mutate k hk).mutate k hk).basis i =
      s.basis i + (if i = k then 0 else ⌊s.toSeed.ε i k⌋) • s.basis k := by
  have h1 : ∀ j, (s.mutate k hk).basis j = s.mutationAut k (s.basis j) :=
    fun j => Module.Basis.map_apply _ _ _
  have h2 : ((s.mutate k hk).mutate k hk).basis i =
      (s.mutate k hk).mutationAut k ((s.mutate k hk).basis i) := Module.Basis.map_apply _ _ _
  rw [h2, mutationAut_basis, mutate_floor_ε]
  by_cases hi : i = k
  · subst hi
    simp [h1]
  · simp only [if_neg hi, h1, mutationAut_basis, ↓reduceIte, smul_neg]
    rw [← sub_eq_add_neg, add_sub_assoc, ← sub_smul, max_zero_sub_max_neg_zero_eq_self]

/-- Two mutations at `k` keep the matrix of the form: `(e_a'', e_b'') = (e_a, e_b)`. -/
theorem form_mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (a b : I) :
    s.form (((s.mutate k hk).mutate k hk).basis a) (((s.mutate k hk).mutate k hk).basis b) =
      s.form (s.basis a) (s.basis b) := by
  have hm : ∀ i, ((⌊s.toSeed.ε i k⌋ : ℤ) : ℚ) = s.form (s.basis i) (s.basis k) * s.d k := by
    intro i
    obtain ⟨n, hn⟩ := s.integral i k fun h => hk h.2
    have he : s.toSeed.ε i k = n := hn
    rw [he, Int.floor_intCast, ← hn]
  have hkk := form_basis_self s k
  rw [mutate_mutate_basis, mutate_mutate_basis]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha; subst hb; simp [hkk]
  · subst ha; simp only [↓reduceIte, if_neg hb, Int.cast_zero, zero_mul, add_zero, hkk, mul_zero]
  · subst hb; simp only [↓reduceIte, if_neg ha, Int.cast_zero, zero_mul, add_zero, hkk,
      mul_zero]
  · simp only [if_neg ha, if_neg hb, hm a, hm b, hkk, mul_zero, add_zero]
    linear_combination (s.form (s.basis a) (s.basis k) * s.d k) *
      s.form_skew (s.basis k) (s.basis b)

/-- Every elementary cluster transformation is undone by a cluster transformation: a seed
isomorphism by its inverse, the mutation at `k` by the mutation at `k` followed by the seed
isomorphism with `σ = 1`. -/
theorem nonempty_clusterTransformation_of_clusterStep {s t : LatticeSeed I Λ}
    (e : s.ClusterStep t) : Nonempty (t.ClusterTransformation s) := by
  cases e with
  | mutate k hk =>
    exact ⟨(Quiver.Path.nil.cons (ClusterStep.mutate (s := s.mutate k hk) k hk :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk)).cons
      (ClusterStep.iso ⟨1, fun _ => Iff.rfl, fun _ => rfl,
        fun a b => (form_mutate_mutate_basis s k hk a b).symm⟩ :
          (s.mutate k hk).mutate k hk ⟶ s)⟩
  | iso e =>
    obtain ⟨f, -⟩ := exists_iso_symm e
    exact ⟨Quiver.Path.nil.cons (ClusterStep.iso f : t ⟶ s)⟩

/-- The objects of the component `G_{|s|}` are exactly the seeds of the class `|s|`: the seeds
that some seed cluster transformation connects to `s`. -/
theorem exists_component_iff_nonempty_clusterTransformation (s t : LatticeSeed I Λ) :
    (∃ x : ClusterModularGroupoid.Component s, (x.obj.as.as : LatticeSeed I Λ) = t) ↔
      Nonempty (s.ClusterTransformation t) := by
  rw [exists_component_iff]
  constructor
  · intro h
    have key : Nonempty (s.ClusterTransformation t) ∧ Nonempty (t.ClusterTransformation s) := by
      induction h with
      | rel a b e =>
        obtain ⟨e⟩ := e
        exact ⟨⟨Quiver.Path.nil.cons (e : a ⟶ b)⟩, nonempty_clusterTransformation_of_clusterStep e⟩
      | refl a => exact ⟨⟨Quiver.Path.nil⟩, ⟨Quiver.Path.nil⟩⟩
      | symm a b _ ih => exact ⟨ih.2, ih.1⟩
      | trans a b c _ _ ih₁ ih₂ =>
        obtain ⟨⟨p⟩, ⟨p'⟩⟩ := ih₁
        obtain ⟨⟨q⟩, ⟨q'⟩⟩ := ih₂
        exact ⟨⟨p.comp q⟩, ⟨q'.comp p'⟩⟩
    exact key.1
  · rintro ⟨c⟩
    induction c with
    | nil => exact Relation.EqvGen.refl _
    | cons c e ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨e⟩)

/-- The class of a seed cluster transformation in the groupoid of all seeds on `(I, Λ)`. -/
def classOf {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨t⟩⟩ :=
  (CategoryTheory.Quotient.functor TrivialHomRel).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

/-- The class of the empty transformation is the identity. -/
theorem classOf_nil (s : LatticeSeed I Λ) :
    classOf (Quiver.Path.nil : s.ClusterTransformation s) = 𝟙 _ :=
  (CategoryTheory.Quotient.functor _).map_id _

/-- The class of a composite is the composite of the classes. -/
theorem classOf_comp {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) : classOf (c.comp d) = classOf c ≫ classOf d := by
  unfold classOf
  rw [Prefunctor.mapPath_comp]
  erw [CategoryTheory.composePath_comp]
  exact (CategoryTheory.Quotient.functor _).map_comp _ _

/-- The class of a trivial seed cluster transformation is the identity. -/
theorem classOf_eq_id_of_isTrivial {s : LatticeSeed I Λ} (c : s.ClusterTransformation s)
    (h : c.IsTrivial) : classOf c = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (TrivialHomRel.of c h)).trans
    ((CategoryTheory.Quotient.functor _).map_id _)

/-- A seed isomorphism followed by the seed isomorphism with the inverse relabelling is a trivial
seed cluster transformation. -/
theorem isTrivial_iso_iso {s t : LatticeSeed I Λ} (e : s.Iso t) (f : t.Iso s)
    (hf : f.σ = e.σ.symm) :
    ClusterTransformation.IsTrivial
      ((Quiver.Path.nil.cons (ClusterStep.iso e : s ⟶ t)).cons (ClusterStep.iso f : t ⟶ s) :
        s.ClusterTransformation s) := by
  intro K _
  have hσ : ∀ i, e.σ.symm (f.σ.symm i) = i := fun i => by rw [hf]; simp
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap,
      Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine s.basis.ext fun i => ?_
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ]
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap,
      Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine s.quasidualBasis.ext fun i => ?_
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ]

/-- The class of a single step is the image of its generator of the free groupoid. -/
theorem classOf_cons_nil {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    classOf (Quiver.Path.nil.cons (e : s ⟶ t)) =
      (CategoryTheory.Quotient.functor TrivialHomRel).map
        ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map e) := by
  show (CategoryTheory.Quotient.functor TrivialHomRel).map
    (𝟙 _ ≫ (Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map e) = _
  rw [Category.id_comp]

/-- The inverse of the class of an elementary cluster transformation is the class of a seed
cluster transformation: that of the inverse seed isomorphism, and for the mutation at `k` that of
the mutation at `k` followed by the seed isomorphism with `σ = 1`. -/
theorem exists_inv_eq_classOf {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    ∃ c : t.ClusterTransformation s,
      inv ((CategoryTheory.Quotient.functor TrivialHomRel).map
        ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map e)) = classOf c := by
  cases e with
  | mutate k hk =>
    let e₀ : ((s.mutate k hk).mutate k hk).Iso s := ⟨1, fun _ => Iff.rfl, fun _ => rfl,
      fun a b => (form_mutate_mutate_basis s k hk a b).symm⟩
    refine ⟨(Quiver.Path.nil.cons (ClusterStep.mutate (s := s.mutate k hk) k hk :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk)).cons
      (ClusterStep.iso e₀ : (s.mutate k hk).mutate k hk ⟶ s), ?_⟩
    exact IsIso.inv_eq_of_hom_inv_id (((congrArg (· ≫ classOf _) (classOf_cons_nil _).symm).trans
      (classOf_comp _ _).symm).trans
        (classOf_eq_id_of_isTrivial _ (test_isTrivial_mutate_mutate s k hk e₀ rfl)))
  | iso e =>
    obtain ⟨f, hf⟩ := exists_iso_symm e
    exact ⟨Quiver.Path.nil.cons (ClusterStep.iso f : t ⟶ s), IsIso.inv_eq_of_hom_inv_id
      (((congrArg (· ≫ classOf _) (classOf_cons_nil _).symm).trans (classOf_comp _ _).symm).trans
        (classOf_eq_id_of_isTrivial _ (isTrivial_iso_iso e f hf)))⟩

/-- Every morphism of the groupoid of seeds on `(I, Λ)` is the class of a seed cluster
transformation: the formal inverses of the steps add no morphism, since the inverse of the class
of a step is the class of a transformation. -/
theorem exists_eq_classOf {s t : LatticeSeed I Λ}
    (f : (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨t⟩⟩) :
    ∃ c : s.ClusterTransformation t, f = classOf c := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor
    (TrivialHomRel (I := I) (Λ := Λ))).map_surjective f
  let P : ∀ {X Y : Quiver.FreeGroupoid (LatticeSeed I Λ)}, (X ⟶ Y) → Prop := fun {X Y} g =>
    (∃ c : LatticeSeed.ClusterTransformation (X.as : LatticeSeed I Λ) Y.as,
        (CategoryTheory.Quotient.functor TrivialHomRel).map g = classOf c) ∧
      ∃ c : LatticeSeed.ClusterTransformation (Y.as : LatticeSeed I Λ) X.as,
        inv ((CategoryTheory.Quotient.functor TrivialHomRel).map g) = classOf c
  have hid : ∀ X : Quiver.FreeGroupoid (LatticeSeed I Λ), P (𝟙 X) := fun X =>
    ⟨⟨Quiver.Path.nil, ((CategoryTheory.Quotient.functor _).map_id _).trans (classOf_nil _).symm⟩,
      ⟨Quiver.Path.nil, (show inv ((CategoryTheory.Quotient.functor TrivialHomRel).map (𝟙 X)) =
        𝟙 _ by simp).trans (classOf_nil _).symm⟩⟩
  have hcomp : ∀ {X Y Z : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : X ⟶ Y) (g : Y ⟶ Z),
      P f → P g → P (f ≫ g) := by
    rintro X Y Z f g ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩
    exact ⟨⟨c.comp d, ((CategoryTheory.Quotient.functor TrivialHomRel).map_comp f g).trans
        ((congrArg₂ (· ≫ ·) hc hd).trans (classOf_comp c d).symm)⟩,
      ⟨d'.comp c', (show inv ((CategoryTheory.Quotient.functor TrivialHomRel).map (f ≫ g)) =
          inv ((CategoryTheory.Quotient.functor TrivialHomRel).map g) ≫
            inv ((CategoryTheory.Quotient.functor TrivialHomRel).map f) by simp).trans
        ((congrArg₂ (· ≫ ·) hd' hc').trans (classOf_comp d' c').symm)⟩⟩
  have hinv : ∀ {X Y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : X ⟶ Y),
      P f → P (Groupoid.inv f) := by
    rintro X Y f ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩
    exact ⟨⟨c', (show (CategoryTheory.Quotient.functor TrivialHomRel).map (Groupoid.inv f) =
          inv ((CategoryTheory.Quotient.functor TrivialHomRel).map f) by
            simp [Groupoid.inv_eq_inv]).trans hc'⟩,
      ⟨c, (show inv ((CategoryTheory.Quotient.functor TrivialHomRel).map (Groupoid.inv f)) =
          (CategoryTheory.Quotient.functor TrivialHomRel).map f by
            simp [Groupoid.inv_eq_inv]).trans hc⟩⟩
  have hof : ∀ {X Y : LatticeSeed I Λ} (e : X ⟶ Y),
      P ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map e) := by
    intro X Y e
    obtain ⟨d, hd⟩ := exists_inv_eq_classOf e
    exact ⟨⟨Quiver.Path.nil.cons e, (classOf_cons_nil e).symm⟩, ⟨d, hd⟩⟩
  suffices H : P g from H.1
  refine CategoryTheory.Quotient.induction (r := Quiver.FreeGroupoid.redStep) (P := P) ?_ g
  intro x y p
  refine Paths.induction (fun {a b} p =>
    P ((CategoryTheory.Quotient.functor Quiver.FreeGroupoid.redStep).map p)) ?_ ?_ p
  · intro v
    exact hid _
  · intro u v w p q ih
    refine hcomp ((CategoryTheory.Quotient.functor Quiver.FreeGroupoid.redStep).map p)
      ((CategoryTheory.Quotient.functor Quiver.FreeGroupoid.redStep).map
        ((Paths.of (Quiver.Symmetrify (LatticeSeed I Λ))).map q)) ih ?_
    cases q with
    | inl e => exact hof e
    | inr e => exact hinv _ (hof e)

/-- Every morphism of the component `G_{|s|}` is the class of a seed cluster transformation
between its two seeds: the morphisms of `G_{|s|}` are the seed cluster transformations, taken
modulo the trivial ones. -/
theorem exists_hom_eq_classOf (s : LatticeSeed I Λ) {x y : ClusterModularGroupoid.Component s}
    (f : x ⟶ y) :
    ∃ c : LatticeSeed.ClusterTransformation (x.obj.as.as : LatticeSeed I Λ) y.obj.as.as,
      f.hom = classOf c :=
  exists_eq_classOf f.hom

/-- The cluster modular group `Γ_s`, defined as the automorphism group of `s` in the groupoid of
all seeds on `(I, Λ)`, is the automorphism group of the object `s` of the component `G_{|s|}`:
the fundamental group of `G_{|s|}` based at `s`. -/
def autComponentEquiv (s : LatticeSeed I Λ) :
    Aut (⟨⟨⟨s⟩⟩, rfl⟩ : ClusterModularGroupoid.Component s) ≃* s.ClusterModularGroup :=
  (ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful _

/-- The identification of `Γ_s` with the automorphism group of `s` in `G_{|s|}` forgets the
component: it sends an automorphism to its underlying morphism of the whole groupoid. -/
theorem autComponentEquiv_hom (s : LatticeSeed I Λ)
    (f : Aut (⟨⟨⟨s⟩⟩, rfl⟩ : ClusterModularGroupoid.Component s)) :
    (autComponentEquiv s f).hom = f.hom.hom :=
  rfl

/-- Every element of the cluster modular group `Γ_s` is the class of a seed cluster
transformation from `s` to itself. -/
theorem exists_clusterModularGroup_hom_eq_classOf (s : LatticeSeed I Λ)
    (γ : s.ClusterModularGroup) : ∃ c : s.ClusterTransformation s, γ.hom = classOf c :=
  exists_eq_classOf γ.hom

end ClusterEnsemble.LatticeSeed.ComponentSanity
