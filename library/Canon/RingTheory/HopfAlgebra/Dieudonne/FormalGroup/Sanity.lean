import Canon.Lemmas.ComplementaryLemmas.Dieudonne.Primitives
import Canon.RingTheory.HopfAlgebra.Dieudonne.FormalGroup
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Injective
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

noncomputable section

universe u v

open CategoryTheory Limits TensorProduct

namespace DieudonneRing

section Field

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- `M(G)` carries compatible projections to the `M(N_ν)`, through which every compatible cone
factors.
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
theorem formalGroupModule_isLimit {n : ℕ} {G : MvFormalGroup k n} [G.IsComm]
    (T : MvFormalGroup.TruncationTower p k G) (c : Cone (T.obj.op ⋙ infinitesimalModule p k)) :
    ∃ g : c.pt ⟶ formalGroupModule p k T,
      ∀ ν, g ≫ limit.π (T.obj.op ⋙ infinitesimalModule p k) ν = c.π.app ν :=
  ⟨limit.lift _ c, fun ν => limit.lift_π c ν⟩

/-- The projection `M(G) → M(N_ν)` factors through `M(G) → M(N_{ν+1}) → M(N_ν)`.
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
theorem formalGroupModule_π_comp {n : ℕ} {G : MvFormalGroup k n} [G.IsComm]
    (T : MvFormalGroup.TruncationTower p k G) (ν : ℕ) :
    (limit.π (T.obj.op ⋙ infinitesimalModule p k) (.op (ν + 1)) ≫
      (infinitesimalModule p k).map (T.obj.map (homOfLE ν.le_succ)).op :
        formalGroupModule p k T ⟶ _) = limit.π (T.obj.op ⋙ infinitesimalModule p k) (.op ν) :=
  limit.w (T.obj.op ⋙ infinitesimalModule p k) (homOfLE ν.le_succ).op

end Field

section Baer

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- Over a principal ideal domain `A` the quotients of the field of fractions satisfy Baer's
criterion. -/
theorem baer_quotient [IsDomain A] [IsPrincipalIdealRing A] (N : Submodule A K) :
    Module.Baer A (K ⧸ N) := fun I g => by
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  obtain rfl | ha := eq_or_ne a 0
  · refine ⟨0, fun x hx => ?_⟩
    obtain rfl : x = 0 := by simpa using hx
    exact (map_zero g).symm
  · obtain ⟨z, hz⟩ := N.mkQ_surjective (g ⟨a, Submodule.mem_span_singleton_self a⟩)
    refine ⟨LinearMap.toSpanSingleton _ _ (N.mkQ (z / algebraMap A K a)), fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Eq.trans ?_ (map_smul g c ⟨a, Submodule.mem_span_singleton_self a⟩).symm
    rw [← hz, LinearMap.toSpanSingleton_apply, ← map_smul, ← map_smul, smul_assoc,
      Algebra.smul_def a, mul_div_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha

/-- Over a discrete valuation ring `A` the linear maps to `K/A` separate the points of a module. -/
theorem exists_apply_ne_zero [IsDomain A] [IsDiscreteValuationRing A] {M : Type*} [AddCommGroup M]
    [Module A M] {m : M} (hm : m ≠ 0) :
    ∃ χ : M →ₗ[A] K ⧸ LinearMap.range (Algebra.linearMap A K), χ m ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hK : algebraMap A K ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero
  let L := LinearMap.toSpanSingleton A M m
  let N := LinearMap.range (Algebra.linearMap A K)
  have h : L.ker ≤ (LinearMap.toSpanSingleton A (K ⧸ N) (N.mkQ (algebraMap A K ϖ)⁻¹)).ker := by
    intro a ha
    have hu : ¬IsUnit a := fun hu => hm ((hu.smul_eq_zero).1 ha)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1
      (hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal a).2 hu)
    refine (map_smul N.mkQ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨b, ?_⟩)
    change algebraMap A K b = (ϖ * b) • (algebraMap A K ϖ)⁻¹
    rw [Algebra.smul_def, map_mul, mul_right_comm, mul_inv_cancel₀ hK, one_mul]
  obtain ⟨χ, hχ⟩ := (baer_quotient N).extension_property (L.ker.liftQ L le_rfl)
    (LinearMap.ker_eq_bot.1 (L.ker.ker_liftQ_eq_bot _ _ le_rfl)) (L.ker.liftQ _ h)
  refine ⟨χ, fun h0 => ?_⟩
  have h1 := LinearMap.congr_fun hχ (L.ker.mkQ 1)
  change χ ((1 : A) • m) = (1 : A) • N.mkQ (algebraMap A K ϖ)⁻¹ at h1
  rw [one_smul, one_smul, h0] at h1
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  refine hϖ.not_isUnit (IsUnit.of_mul_eq_one b (IsFractionRing.injective A K ?_))
  change algebraMap A K b = _ at hb
  rw [map_mul, hb, map_one, mul_inv_cancel₀ hK]

end Baer

section Duality

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {M M' : Type u} [AddCommGroup M] [Module (DieudonneRing p k) M] [AddCommGroup M']
  [Module (DieudonneRing p k) M']

/-- The dual `M*` separates the points of `M`. -/
theorem exists_dualCarrier_ne_zero {m : M} (hm : m ≠ 0) : ∃ χ : dualCarrier p k M, χ.1 m ≠ 0 := by
  let : Module (WittVector p k) M := Module.compHom M (ι : WittVector p k →+* DieudonneRing p k)
  obtain ⟨χ, hχ⟩ := exists_apply_ne_zero (A := WittVector p k)
    (K := FractionRing (WittVector p k)) hm
  exact ⟨⟨χ.toAddMonoidHom, fun c m => map_smul χ c m⟩, hχ⟩

/-- The duality `M ↦ M*` takes injections to surjections. -/
theorem dualMap_surjective {f : M →ₗ[DieudonneRing p k] M'} (hf : Function.Injective f) :
    Function.Surjective (dualMap f) := fun χ => by
  let : Module (WittVector p k) M := Module.compHom M (ι : WittVector p k →+* DieudonneRing p k)
  let : Module (WittVector p k) M' := Module.compHom M' (ι : WittVector p k →+* DieudonneRing p k)
  obtain ⟨ψ, hψ⟩ := (baer_quotient (A := WittVector p k) (K := FractionRing (WittVector p k))
    _).extension_property
    ({ toFun := f, map_add' := map_add f, map_smul' := fun c m => map_smul f (ι c) m } :
      M →ₗ[WittVector p k] M') hf
    ({ toFun := χ.1, map_add' := map_add χ.1, map_smul' := χ.2 } :
      M →ₗ[WittVector p k] FracQuot p k)
  exact ⟨⟨ψ.toAddMonoidHom, fun c m => map_smul ψ c m⟩,
    Subtype.ext (AddMonoidHom.ext fun m => LinearMap.congr_fun hψ m)⟩

end Duality

section Tower

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

open ComplementaryLemmas.Dieudonne HopfAlgebra

/-- An injective map `φ : H → H'` of bialgebras induces an injection `DM(H) → DM(H')`. -/
theorem mapLinear_injective {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
    [Bialgebra k H'] {φ : H →ₐc[k] H'} (hφ : Function.Injective φ) :
    Function.Injective (mapLinear p φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    have h := (map_of φ n f).symm.trans hx
    rw [map_eq_zero_iff _ (of_injective n)] at h
    refine (congrArg (DieudonneModule.of p k H n) (levelHom_injective (coordRing_hom_ext fun j =>
      hφ ?_))).trans (map_zero _)
    rw [levelHom_zero_wittCoordinate, map_zero, ← levelHom_zero_wittCoordinate (p := p) (κ := k) j,
      ← h]
    rfl

/-- A closed immersion `N → N'` induces a surjection `M(N') → M(N)`.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
theorem infinitesimalModule_map_surjective {N N' : FiniteCommGroupScheme k} (f : N ⟶ N')
    (hf : Function.Surjective (FiniteCommGroupScheme.bialgHom f)) :
    Function.Surjective ((infinitesimalModule p k).map f.op) :=
  dualMap_surjective <| mapLinear_injective fun (φ φ' : Hopf.Dual k N.carrier) h =>
    Hopf.Dual.ext fun x => by
      obtain ⟨y, rfl⟩ := hf x
      exact DFunLike.congr_fun (F := Hopf.Dual k N'.carrier) h y

/-- The linear form `a ↦ δ a` with `δ (a b) = ε a δ b + δ a ε b` is a primitive element of the dual
Hopf algebra. -/
theorem mem_primitives_cartierDual {N : FiniteCommGroupScheme k} (φ : Hopf.Dual k N.carrier)
    (hφ : ∀ a b, φ (a * b) =
      φ a * Coalgebra.counit (R := k) b + Coalgebra.counit (R := k) a * φ b) :
    (φ : N.cartierDual.dual.carrier) ∈ Bialgebra.primitives k N.cartierDual.dual.carrier := by
  have h : Hopf.Dual.comul k N.carrier φ = φ ⊗ₜ 1 + 1 ⊗ₜ φ := Hopf.Dual.tensor_ext fun x y => by
    rw [Hopf.Dual.dualDistrib_comul_tmul, hφ, map_add, LinearMap.add_apply,
      Hopf.Dual.dualDistrib_tmul, Hopf.Dual.dualDistrib_tmul, Hopf.Dual.one_apply,
      Hopf.Dual.one_apply]
  exact h

variable {n : ℕ} {G : MvFormalGroup k n}

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
/-- Each transition `N_ν → N_{ν+1}` of a truncation tower is a closed immersion: its Hopf algebra
map `k[X]/(X_i^{p^{ν+1}}) → k[X]/(X_i^{p^ν})` is surjective (it sends each generator `X_i` to
`X_i`).
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
theorem TruncationTower.bialgHom_map_surjective (T : MvFormalGroup.TruncationTower p k G) (ν : ℕ) :
    Function.Surjective (FiniteCommGroupScheme.bialgHom (T.obj.map (homOfLE ν.le_succ))) := by
  intro b
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (T.equiv ν b)
  refine ⟨MvPolynomial.aeval
    (fun i => (T.equiv (ν + 1)).symm (Ideal.Quotient.mk _ (MvPolynomial.X i))) q, ?_⟩
  have h := MvPolynomial.aeval_unique
    ((T.equiv ν).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k _))
  have e : b = MvPolynomial.aeval
      (fun i => (T.equiv ν).symm (Ideal.Quotient.mk _ (MvPolynomial.X i))) q := by
    have := congrArg (fun f => f q) h
    simpa [hq, Function.comp_def] using this
  rw [e, ← funext (T.map_X ν)]
  exact MvPolynomial.comp_aeval_apply
    (φ := (FiniteCommGroupScheme.bialgHom (T.obj.map (homOfLE ν.le_succ))).toAlgHom) (p := q) _

omit [CharP k p] [PerfectRing k p] in
/-- For `ν ≥ 1` the coefficient of `X_i` is a linear form on `A(N_ν)` which is a primitive element
of the dual Hopf algebra. -/
theorem exists_primitive (T : MvFormalGroup.TruncationTower p k G) (i : Fin n) (ν : ℕ) :
    ∃ φ : Bialgebra.primitives k (T.obj.obj (ν + 1)).cartierDual.dual.carrier, φ ≠ 0 := by
  set N := T.obj.obj (ν + 1)
  have hq : p ^ (ν + 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h2 : 2 ≤ p ^ (ν + 1) :=
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow ν.succ_ne_zero p)
  let x : Fin n → N.carrier := fun j => (T.equiv (ν + 1)).symm (Ideal.Quotient.mk _ (.X j))
  let δ₀ := Ideal.Quotient.liftₐ (Ideal.span (Set.range fun i : Fin n => (.X i) ^ p ^ (ν + 1)))
    (MvPolynomial.aeval (Pi.single i (DualNumber.eps : DualNumber k)) :
      MvPolynomial (Fin n) k →ₐ[k] DualNumber k) fun a ha => by
        refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker _) ha
        rintro _ ⟨j, rfl⟩
        refine RingHom.mem_ker.2 ((map_pow _ _ _).trans ?_)
        refine (congrArg (· ^ _) (MvPolynomial.aeval_X _ j)).trans (pow_eq_zero_of_le h2 ?_)
        obtain rfl | hj := eq_or_ne j i
        · rw [Pi.single_eq_same, DualNumber.eps_pow_two]
        · rw [Pi.single_eq_of_ne hj, zero_pow two_ne_zero]
  let δ : N.carrier →ₐ[k] DualNumber k := δ₀.comp (T.equiv (ν + 1)).toAlgHom
  have hx0 (γ : N.carrier →ₐ[k] k) (j : Fin n) : γ (x j) = 0 := by
    refine (pow_eq_zero_iff hq).1 ((map_pow γ _ _).symm.trans ?_)
    rw [← map_pow, ← map_pow]
    refine (congrArg (fun b => γ ((T.equiv (ν + 1)).symm b)) (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_range_self j)))).trans ?_
    rw [map_zero, map_zero]
  have hδ (a) : (δ a).fst = Coalgebra.counit (R := k) a := by
    have h : ((TrivSqZeroExt.fstHom k k k).comp δ).comp (T.equiv (ν + 1)).symm.toAlgHom =
        (Bialgebra.counitAlgHom k N.carrier).comp (T.equiv (ν + 1)).symm.toAlgHom :=
      Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j =>
        (hx0 ((TrivSqZeroExt.fstHom k k k).comp δ) j).trans
          (hx0 (Bialgebra.counitAlgHom k _) j).symm)
    simpa using DFunLike.congr_fun h (T.equiv (ν + 1) a)
  have hx : (δ (x i)).snd = 1 := by
    have : δ (x i) = DualNumber.eps :=
      (congrArg δ₀ ((T.equiv (ν + 1)).apply_symm_apply _)).trans
        ((MvPolynomial.aeval_X _ i).trans (Pi.single_eq_same _ _))
    rw [this, DualNumber.snd_eps]
  refine ⟨⟨_, mem_primitives_cartierDual ((Hopf.Dual.linearEquiv k N.carrier).symm
    (TrivSqZeroExt.sndHom k k ∘ₗ δ.toLinearMap)) fun a b => ?_⟩, fun h => ?_⟩
  · change (δ (a * b)).snd = (δ a).snd * Coalgebra.counit b + Coalgebra.counit a * (δ b).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hδ, hδ]
    exact add_comm _ _
  · exact one_ne_zero (hx.symm.trans
      (DFunLike.congr_fun (F := Hopf.Dual k N.carrier) (congrArg Subtype.val h) (x i)))

/-- In a sequence of surjections the limit projects onto every term. -/
theorem limit_π_surjective {R : Type u} [Ring R] (F : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (hF : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op)) (ν : ℕ) :
    Function.Surjective (limit.π F (.op ν)) := fun y => by
  let s : ℕ ⥤ ℕ := (show Monotone fun n => ν + n from fun _ _ h => Nat.add_le_add_left h ν).functor
  obtain ⟨z, rfl⟩ := Concrete.surjective_π_app_zero_of_surjective_map (limit.isLimit (s.op ⋙ F))
    (fun n => hF (ν + n)) y
  let α : s.op ⋙ F ⟶ F :=
    { app := fun n => F.map (homOfLE (Nat.le_add_left n.unop ν)).op
      naturality := fun _ _ _ => (F.map_comp _ _).symm.trans
        ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)) }
  exact ⟨limMap α z, (ConcreteCategory.congr_hom (limMap_π α (.op ν)) z).trans
    (ConcreteCategory.congr_hom (limit.w (s.op ⋙ F) (homOfLE (Nat.zero_le ν)).op) z)⟩

/-- The Dieudonné module of a formal group law of positive dimension is not zero.
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
theorem nontrivial_formalGroupModule [G.IsComm] (T : MvFormalGroup.TruncationTower p k G)
    (i : Fin n) : Nontrivial (formalGroupModule p k T) := by
  obtain ⟨φ, hφ⟩ := exists_primitive T i 0
  obtain ⟨χ, hχ⟩ := exists_dualCarrier_ne_zero (p := p) (k := k)
    ((map_ne_zero_iff _ (primitivesHom_injective (p := p))).2 hφ)
  obtain ⟨z, hz⟩ := limit_π_surjective (T.obj.op ⋙ infinitesimalModule p k)
    (fun ν => infinitesimalModule_map_surjective _
      (TruncationTower.bialgHom_map_surjective T ν)) 1 χ
  refine ⟨z, 0, fun h => hχ ?_⟩
  have h0 : χ = 0 := hz.symm.trans ((congrArg _ h).trans
    (map_zero (limit.π (T.obj.op ⋙ infinitesimalModule p k) (.op 1)).hom))
  rw [h0]
  rfl

omit [CharP k p] [PerfectRing k p] in
/-- `DM(H) = 0` if the augmentation ideal of `H` is zero. -/
theorem subsingleton_dieudonneModule {H : Type u} [CommRing H] [Bialgebra k H]
    (hH : ∀ x : H, Coalgebra.counit (R := k) x = 0 → x = 0) :
    Subsingleton (DieudonneModule p k H) :=
  subsingleton_of_forall_eq 0 fun x => by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih n f =>
      refine (congrArg (DieudonneModule.of p k H n) (levelHom_injective (coordRing_hom_ext
        fun j => ?_))).trans (map_zero _)
      rw [levelHom_zero_wittCoordinate]
      exact hH _ ((CoalgHomClass.counit_comp_apply (levelHom f) _).trans
        (MvPolynomial.aeval_X (fun _ => (0 : k)) j))

/-- The Dieudonné module of the zero-dimensional formal group law is zero.
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
theorem subsingleton_formalGroupModule {G : MvFormalGroup k 0} [G.IsComm]
    (T : MvFormalGroup.TruncationTower p k G) : Subsingleton (formalGroupModule p k T) := by
  refine ⟨fun z z' => Concrete.limit_ext (T.obj.op ⋙ infinitesimalModule p k) z z' fun ν => ?_⟩
  have : Subsingleton (DieudonneModule p k (T.obj.obj ν.unop).cartierDual.dual.carrier) :=
    subsingleton_dieudonneModule fun (φ : Hopf.Dual k (T.obj.obj ν.unop).carrier) hφ =>
      Hopf.Dual.ext fun a => by
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (T.equiv ν.unop a)
        rw [MvPolynomial.eq_C_of_isEmpty q] at hq
        have ha : a = MvPolynomial.coeff 0 q • 1 := (T.equiv ν.unop).injective <| by
          rw [← hq, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [ha, map_smul, show φ 1 = 0 from hφ, smul_zero]
        rfl
  exact Subtype.ext (AddMonoidHom.ext fun m =>
    have hm : m = 0 := this.elim m 0
    (congrArg _ hm).trans ((map_zero _).trans ((congrArg _ hm).trans (map_zero _)).symm))

end Tower

end DieudonneRing

end
