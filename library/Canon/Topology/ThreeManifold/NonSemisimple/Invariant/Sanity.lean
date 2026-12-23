import Canon.Topology.ThreeManifold.NonSemisimple.Invariant
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

namespace FirstCohomologyClass.Sanity

open Set unitInterval


section Laws

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- A class vanishes on constant loops. -/
theorem toFun_refl (ω : FirstCohomologyClass X A) (x : X) : ω.toFun (Path.refl x) = 0 := by
  have h := ω.trans (Path.refl x) (Path.refl x)
  rw [ω.homotopic (Path.Homotopic.refl_trans (Path.refl x))] at h
  exact left_eq_add.1 h

/-- A class takes opposite values on a loop and on the same loop run backwards. -/
theorem toFun_symm (ω : FirstCohomologyClass X A) {x : X} (γ : Path x x) :
    ω.toFun γ.symm = -ω.toFun γ := by
  have h := ω.trans γ γ.symm
  rw [ω.homotopic (Path.Homotopic.trans_symm γ), toFun_refl] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- A class vanishes on a path followed by its reverse, a loop at the end of the path. -/
theorem toFun_symm_trans (ω : FirstCohomologyClass X A) {x y : X} (p : Path x y) :
    ω.toFun (p.symm.trans p) = 0 := by
  rw [ω.homotopic (Path.Homotopic.symm_trans p), toFun_refl]

/-- The values of a class do not depend on the order in which two loops are run: the values
lie in an abelian group. -/
theorem toFun_trans_comm (ω : FirstCohomologyClass X A) {x : X} (γ γ' : Path x x) :
    ω.toFun (γ.trans γ') = ω.toFun (γ'.trans γ) := by
  rw [ω.trans, ω.trans, add_comm]

/-- Moving the base point along a path does not change the value of a class. -/
theorem toFun_conj (ω : FirstCohomologyClass X A) {x y : X} (p : Path x y) (γ : Path x x) :
    ω.toFun ((p.symm.trans γ).trans p) = ω.toFun γ :=
  ω.conj p γ

/-- On a path-connected space a class is determined by its values on the loops based at one
point: two classes that agree on the loops at `x₀` agree on every loop. -/
theorem toFun_eq_of_forall_loop_eq [PathConnectedSpace X] (ω ω' : FirstCohomologyClass X A)
    (x₀ : X) (h : ∀ γ : Path x₀ x₀, ω.toFun γ = ω'.toFun γ) {x : X} (γ : Path x x) :
    ω.toFun γ = ω'.toFun γ := by
  rw [← ω.conj (PathConnectedSpace.somePath x x₀) γ,
    ← ω'.conj (PathConnectedSpace.somePath x x₀) γ]
  exact h _

/-- On a path-connected space every homomorphism `π₁(X, x₀) → A`, given as a homotopy invariant
additive function on the loops at `x₀`, is the restriction of a class. -/
theorem exists_toFun_eq_of_loop_hom [PathConnectedSpace X] (x₀ : X) (f : Path x₀ x₀ → A)
    (h₁ : ∀ γ γ' : Path x₀ x₀, γ.Homotopic γ' → f γ = f γ')
    (h₂ : ∀ γ γ' : Path x₀ x₀, f (γ.trans γ') = f γ + f γ') :
    ∃ ω : FirstCohomologyClass X A, ∀ γ : Path x₀ x₀, ω.toFun γ = f γ := by
  have hrefl : f (Path.refl x₀) = 0 := by
    have h := h₂ (Path.refl x₀) (Path.refl x₀)
    rw [Path.refl_trans_refl] at h
    exact left_eq_add.1 h
  have hinv : ∀ g g' : Path x₀ x₀, (g.trans g').Homotopic (Path.refl x₀) → f g + f g' = 0 := by
    intro g g' h
    rw [← h₂, h₁ _ _ h, hrefl]
  have cancel : ∀ {a b c : X} (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient b c),
      P.symm.trans (P.trans Q) = Q := by
    intro a b c P Q
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let p : ∀ x : X, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  refine ⟨{ toFun := fun {x} γ => f (((p x).trans γ).trans (p x).symm)
            homotopic := fun {x} {γ γ'} h => h₁ _ _
              ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) h)
                (Path.Homotopic.refl _)))
            trans := ?_
            conj := ?_ }, ?_⟩
  · intro x γ γ'
    rw [← h₂]
    apply h₁
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, cancel]
  · intro x y q γ
    have e : f (((p y).trans ((q.symm.trans γ).trans q)).trans (p y).symm) =
        f (((((p y).trans q.symm).trans (p x).symm).trans
          (((p x).trans γ).trans (p x).symm)).trans (((p x).trans q).trans (p y).symm)) := by
      apply h₁
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, cancel]
    have e' : ((((p y).trans q.symm).trans (p x).symm).trans
        (((p x).trans q).trans (p y).symm)).Homotopic (Path.refl x₀) := by
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, cancel, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.mk_refl]
    rw [e, h₂, h₂, add_right_comm, hinv _ _ e', zero_add]
  · intro γ
    change f (((p x₀).trans γ).trans (p x₀).symm) = f γ
    rw [h₂, h₂, add_right_comm, hinv _ _ (Path.Homotopic.trans_symm _), zero_add]

/-- The restriction of a class to the loops at `x₀`, as a homomorphism from Mathlib's
fundamental group `π₁(X, x₀)` to `A`. -/
noncomputable def toHom (ω : FirstCohomologyClass X A) (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative A where
  toFun g := Multiplicative.ofAdd
    (Quotient.lift (fun γ : Path x₀ x₀ => ω.toFun γ) (fun _ _ h => ω.homotopic h)
      (FundamentalGroup.toPath g))
  map_one' := congrArg Multiplicative.ofAdd (toFun_refl ω x₀)
  map_mul' g g' := by
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    induction g' using Path.Homotopic.Quotient.ind with | mk γ' =>
    exact congrArg Multiplicative.ofAdd ((ω.trans γ' γ).trans (add_comm _ _))

/-- That homomorphism takes the homotopy class of a loop to the value of the class on the
loop. -/
theorem toHom_apply (ω : FirstCohomologyClass X A) {x₀ : X} (γ : Path x₀ x₀) :
    toHom ω x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (ω.toFun γ) :=
  rfl

/-- On a path-connected space, restriction to the loops at a point `x₀` is a bijection from the
classes onto the homomorphisms `π₁(X, x₀) → A`: the classes are `Hom(π₁(X, x₀), A)`, which the
universal coefficient theorem identifies with `H¹(X; A)`. -/
theorem toHom_bijective [PathConnectedSpace X] (x₀ : X) :
    Function.Bijective fun ω : FirstCohomologyClass X A => toHom ω x₀ := by
  constructor
  · intro ω ω' h
    have h' : ∀ {x : X} (γ : Path x x), ω.toFun γ = ω'.toFun γ :=
      toFun_eq_of_forall_loop_eq ω ω' x₀ fun γ =>
        Multiplicative.ofAdd.injective ((toHom_apply ω γ).symm.trans
          ((DFunLike.congr_fun h _).trans (toHom_apply ω' γ)))
    cases ω
    cases ω'
    congr
    funext x γ
    exact h' γ
  · intro φ
    obtain ⟨ω, hω⟩ := exists_toFun_eq_of_loop_hom x₀
      (fun γ => (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd)
      (fun γ γ' h => by rw [Path.Homotopic.Quotient.eq.2 h])
      (fun γ γ' => by
        have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') *
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := rfl
        rw [e, map_mul, toAdd_mul, add_comm])
    refine ⟨ω, MonoidHom.ext fun g => ?_⟩
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    exact (toHom_apply ω γ).trans (congrArg Multiplicative.ofAdd (hω γ))

/-- On a simply connected space, such as the real line, every class vanishes on every loop. -/
theorem toFun_eq_zero_of_simplyConnected [SimplyConnectedSpace X] (ω : FirstCohomologyClass X A)
    {x : X} (γ : Path x x) : ω.toFun γ = 0 := by
  rw [ω.homotopic (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)), toFun_refl]

/-- On the real line every class vanishes on every loop. -/
theorem toFun_real (ω : FirstCohomologyClass ℝ A) {x : ℝ} (γ : Path x x) : ω.toFun γ = 0 :=
  toFun_eq_zero_of_simplyConnected ω γ

end Laws

section Circle

/-- The covering `ℝ → ℝ/ℤ`. -/
theorem cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)

/-- A chosen real number over a point of the circle. -/
noncomputable def rep (x : AddCircle (1 : ℝ)) : ℝ := (QuotientAddGroup.mk_surjective x).choose

theorem rep_spec (x : AddCircle (1 : ℝ)) : x = ((rep x : ℝ) : AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk_surjective x).choose_spec.symm

/-- The lift of a path, started at `a` over its source, moves by an amount that does not depend
on `a`. -/
theorem liftPath_sub_eq {x y : AddCircle (1 : ℝ)} (γ : Path x y) {a b : ℝ}
    (ha : x = (a : AddCircle (1 : ℝ))) (hb : x = (b : AddCircle (1 : ℝ))) :
    cov.liftPath γ b (γ.source.trans hb) 1 - b = cov.liftPath γ a (γ.source.trans ha) 1 - a := by
  have hab : ((b - a : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← hb, ← ha, sub_self]
  have key : (fun t => cov.liftPath γ a (γ.source.trans ha) t + (b - a)) =
      cov.liftPath γ b (γ.source.trans hb) := by
    refine (cov.eq_liftPath_iff (γ.source.trans hb)).mpr ⟨?_, ?_, ?_⟩
    · exact (map_continuous _).add continuous_const
    · funext t
      change ((cov.liftPath γ a (γ.source.trans ha) t + (b - a) : ℝ) : AddCircle (1 : ℝ)) = γ t
      rw [AddCircle.coe_add, hab, add_zero]
      exact congr_fun (cov.liftPath_lifts γ a (γ.source.trans ha)) t
    · rw [cov.liftPath_zero]
      ring
  have h1 : cov.liftPath γ a (γ.source.trans ha) 1 + (b - a) =
      cov.liftPath γ b (γ.source.trans hb) 1 := congr_fun key 1
  linarith

/-- The winding of a path in the circle `ℝ/ℤ`: how far its lift through `ℝ → ℝ/ℤ` moves. -/
noncomputable def wind {x y : AddCircle (1 : ℝ)} (γ : Path x y) : ℝ :=
  cov.liftPath γ (rep x) (γ.source.trans (rep_spec x)) 1 - rep x

theorem wind_eq {x y : AddCircle (1 : ℝ)} (γ : Path x y) {a : ℝ}
    (ha : x = (a : AddCircle (1 : ℝ))) :
    wind γ = cov.liftPath γ a (γ.source.trans ha) 1 - a :=
  liftPath_sub_eq γ ha (rep_spec x)

theorem liftPath_one_spec {x y : AddCircle (1 : ℝ)} (γ : Path x y) {a : ℝ}
    (ha : x = (a : AddCircle (1 : ℝ))) :
    y = ((cov.liftPath γ a (γ.source.trans ha) 1 : ℝ) : AddCircle (1 : ℝ)) :=
  (γ.target.symm.trans (congr_fun (cov.liftPath_lifts γ a (γ.source.trans ha)) 1).symm)

theorem wind_eq_of_homotopic {x y : AddCircle (1 : ℝ)} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    wind γ = wind γ' :=
  congrArg (fun r : ℝ => r - rep x)
    (cov.liftPath_apply_one_eq_of_homotopicRel h (rep x) (γ.source.trans (rep_spec x))
      (γ'.source.trans (rep_spec x)))

theorem wind_trans {x y z : AddCircle (1 : ℝ)} (γ : Path x y) (γ' : Path y z) :
    wind (γ.trans γ') = wind γ + wind γ' := by
  have hx := rep_spec x
  have h1 := congrArg (fun f : C(I, ℝ) => f 1) (cov.liftPath_trans hx γ γ')
  simp only [ContinuousMap.coe_coe, Path.target] at h1
  have h2 := wind_eq γ' (liftPath_one_spec γ hx)
  have h1' : cov.liftPath (γ.trans γ') (rep x) ((γ.trans γ').source.trans hx) 1 =
      cov.liftPath γ' (cov.liftPath γ (rep x) (γ.source.trans hx) 1)
        (γ'.source.trans (liftPath_one_spec γ hx)) 1 := h1
  rw [wind_eq (γ.trans γ') hx, wind_eq γ hx, h2, h1']
  ring

theorem wind_symm {x y : AddCircle (1 : ℝ)} (γ : Path x y) : wind γ.symm = -wind γ := by
  have hx := rep_spec x
  have hy := liftPath_one_spec γ hx
  have key : (fun t => cov.liftPath γ (rep x) (γ.source.trans hx) (σ t)) =
      cov.liftPath γ.symm _ (γ.symm.source.trans hy) := by
    refine (cov.eq_liftPath_iff (γ.symm.source.trans hy)).mpr ⟨?_, ?_, ?_⟩
    · exact (map_continuous _).comp continuous_symm
    · funext t
      exact congr_fun (cov.liftPath_lifts γ (rep x) (γ.source.trans hx)) (σ t)
    · rw [symm_zero]
  have h1 := congr_fun key 1
  simp only [symm_one, cov.liftPath_zero] at h1
  rw [wind_eq γ.symm hy, wind_eq γ hx, ← h1]
  ring

/-- The winding of a loop is an integer. -/
theorem exists_int_wind {x : AddCircle (1 : ℝ)} (γ : Path x x) : ∃ n : ℤ, wind γ = n := by
  have h := (liftPath_one_spec γ (rep_spec x)).symm.trans (rep_spec x)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [wind, ← hn]; simp⟩

/-- The loop once around the circle. -/
noncomputable def loop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := cov.continuous.comp continuous_subtype_val
  source' := rfl
  target' := AddCircle.coe_period (1 : ℝ)

theorem wind_loop : wind loop = 1 := by
  have h0 : (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := rfl
  have key : (fun t : I => (t : ℝ)) = cov.liftPath loop 0 (loop.source.trans h0) := by
    refine (cov.eq_liftPath_iff (loop.source.trans h0)).mpr ⟨continuous_subtype_val, rfl, rfl⟩
  have h1 := congr_fun key 1
  rw [wind_eq loop h0, ← h1]
  norm_num

/-- The class on the circle `ℝ/ℤ` with value `c` on the loop once around: a loop of winding
number `n` has value `n c`, read in `ℂ/2ℤ`. -/
noncomputable def windingClass (c : ℂ) :
    FirstCohomologyClass (AddCircle (1 : ℝ)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun γ := ((wind γ * c : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  homotopic h := by rw [wind_eq_of_homotopic h]
  trans γ γ' := by
    rw [wind_trans, Complex.ofReal_add, add_mul]
    rfl
  conj p γ := by
    rw [wind_trans, wind_trans, wind_symm]
    congr 2
    push_cast
    ring

/-- The value of that class on the loop once around the circle is `c`. -/
theorem windingClass_loop (c : ℂ) :
    (windingClass c).toFun loop = (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  change (((wind loop : ℝ) : ℂ) * c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = c
  rw [wind_loop, Complex.ofReal_one, one_mul]

/-- The segment from `a` to `b` in the line, carried to the circle. -/
noncomputable def arc (a b : ℝ) : Path (a : AddCircle (1 : ℝ)) (b : AddCircle (1 : ℝ)) :=
  (Path.segment a b).map cov.continuous

/-- A path in the circle that winds by `b - a` from the point under `a` is homotopic, rel
endpoints, to the arc under the segment from `a` to `b`. -/
theorem homotopic_arc {x y : AddCircle (1 : ℝ)} (γ : Path x y) {a b : ℝ}
    (ha : x = (a : AddCircle (1 : ℝ))) (hb : y = (b : AddCircle (1 : ℝ))) (h : wind γ = b - a) :
    γ.Homotopic ((arc a b).cast ha hb) := by
  have h1 : cov.liftPath γ a (γ.source.trans ha) 1 = b := by
    rw [wind_eq γ ha] at h
    linarith
  let L : Path a b := ⟨cov.liftPath γ a (γ.source.trans ha), cov.liftPath_zero .., h1⟩
  have hL : γ = (L.map cov.continuous).cast ha hb := by
    ext t
    exact (congr_fun (cov.liftPath_lifts γ a (γ.source.trans ha)) t).symm
  rw [hL]
  subst ha
  subst hb
  exact (SimplyConnectedSpace.paths_homotopic L (Path.segment a b)).map ⟨_, cov.continuous⟩

theorem wind_arc (a b : ℝ) : wind (arc a b) = b - a := by
  have key : ((Path.segment a b : Path a b) : I → ℝ) =
      cov.liftPath (arc a b) a ((arc a b).source.trans rfl) :=
    (cov.eq_liftPath_iff ((arc a b).source.trans rfl)).mpr
      ⟨map_continuous _, rfl, (Path.segment a b).source⟩
  rw [wind_eq (arc a b) rfl, ← congr_fun key 1, Path.target]

/-- Two loops at `0` in the circle with the same winding have the same value for every class. -/
theorem toFun_eq_of_wind_eq {A : Type*} [AddCommGroup A]
    (ω : FirstCohomologyClass (AddCircle (1 : ℝ)) A) {γ γ' : Path (0 : AddCircle (1 : ℝ)) 0}
    (h : wind γ = wind γ') : ω.toFun γ = ω.toFun γ' := by
  have h0 : (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := rfl
  have hy := (liftPath_one_spec γ h0)
  have hw : cov.liftPath γ 0 (γ.source.trans h0) 1 = wind γ := by rw [wind_eq γ h0, sub_zero]
  rw [hw] at hy
  exact ω.homotopic ((homotopic_arc γ h0 hy (sub_zero _).symm).trans
    (homotopic_arc γ' h0 hy (h.symm.trans (sub_zero _).symm)).symm)

/-- The first cohomology of the circle: a class is determined by its value on the loop once
around, the value on a loop of winding number `n` being `n` times that value. -/
theorem toFun_circle_eq_zsmul {A : Type*} [AddCommGroup A]
    (ω : FirstCohomologyClass (AddCircle (1 : ℝ)) A) (γ : Path (0 : AddCircle (1 : ℝ)) 0) {n : ℤ}
    (hn : wind γ = n) : ω.toFun γ = n • ω.toFun loop := by
  induction n using Int.induction_on generalizing γ with
  | zero =>
    rw [zero_smul, toFun_eq_of_wind_eq ω (γ' := Path.refl 0) (by
      rw [hn]
      have h := wind_trans (Path.refl (0 : AddCircle (1 : ℝ))) (Path.refl 0)
      rw [Path.refl_trans_refl] at h
      push_cast
      linarith), toFun_refl]
  | succ k ih =>
    have h := ih (γ.trans loop.symm) (by
      rw [wind_trans, wind_symm, wind_loop, hn]
      push_cast
      ring)
    rw [ω.trans, toFun_symm] at h
    rw [add_smul, one_smul, ← h]
    abel
  | pred k ih =>
    have h := ih (γ.trans loop) (by
      rw [wind_trans, wind_loop, hn]
      push_cast
      ring)
    rw [ω.trans] at h
    rw [sub_smul, one_smul, ← h]
    abel

/-- A class takes one value on homotopic loops wherever their base point is moved along a
homotopy: freely homotopic loops have the same value. -/
theorem toFun_eq_of_free_homotopy {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
    (ω : FirstCohomologyClass X A) {x y : X} {γ : Path x x} {γ' : Path y y} (p : Path x y)
    (h : (γ.trans p).Homotopic (p.trans γ')) : ω.toFun γ = ω.toFun γ' := by
  rw [← ω.conj p γ]
  refine ω.homotopic ?_
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, h, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- On the torus the diagonal loop has the sum of the values of the two coordinate loops. -/
theorem toFun_diagonal {A : Type*} [AddCommGroup A]
    (ω : FirstCohomologyClass (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) A) :
    ω.toFun (loop.prod loop) =
      ω.toFun (loop.prod (Path.refl 0)) + ω.toFun ((Path.refl 0).prod loop) := by
  rw [← ω.trans]
  refine ω.homotopic ?_
  rw [← Path.Homotopic.Quotient.eq, Path.trans_prod_eq_prod_trans,
    Path.Homotopic.Quotient.eq]
  exact Nonempty.map2 Path.Homotopic.prodHomotopy (Path.Homotopic.trans_refl loop).symm
    (Path.Homotopic.refl_trans loop).symm

/-- Two classes on the circle with the same value on the loop once around have the same values on
every loop, and every element is the value of some class: `H¹(S¹; ℂ/2ℤ) = ℂ/2ℤ`. -/
theorem windingClass_unique (c : ℂ)
    (ω : FirstCohomologyClass (AddCircle (1 : ℝ)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h : ω.toFun loop = (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) {x : AddCircle (1 : ℝ)}
    (γ : Path x x) : ω.toFun γ = (windingClass c).toFun γ := by
  refine toFun_eq_of_forall_loop_eq ω (windingClass c) 0 (fun δ => ?_) γ
  obtain ⟨n, hn⟩ := exists_int_wind δ
  rw [toFun_circle_eq_zsmul ω δ hn, toFun_circle_eq_zsmul (windingClass c) δ hn, h,
    windingClass_loop]

end Circle

section Integral

/-- The image of the integers in `ℂ/2ℤ` has the two elements `0` and `1`: it is `ℤ/2ℤ`. -/
theorem mem_range_intCast_iff (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    a ∈ range (fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ↔
      a = 0 ∨ a = ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by push_cast; ring⟩
    · right
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-k, by push_cast; ring⟩
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- A class is integral exactly when each of its values is `0` or `1` in `ℂ/2ℤ`. -/
theorem isIntegral_iff_zero_or_one {X : Type*} [TopologicalSpace X]
    (ω : FirstCohomologyClass X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ω.IsIntegral ↔ ∀ (x : X) (γ : Path x x),
      ω.toFun γ = 0 ∨ ω.toFun γ = ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  forall₂_congr fun _ _ => mem_range_intCast_iff _

/-- On a simply connected space every class is integral. -/
theorem isIntegral_of_simplyConnected {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (ω : FirstCohomologyClass X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : ω.IsIntegral := fun x γ =>
  ⟨0, by rw [toFun_eq_zero_of_simplyConnected ω γ]; simp⟩

/-- The class on the circle with value `c` on the loop once around is integral exactly when
`c` is an integer modulo `2`. -/
theorem isIntegral_windingClass_iff (c : ℂ) :
    (windingClass c).IsIntegral ↔ ∃ n : ℤ, ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 0 loop
    exact ⟨n, hn.trans (windingClass_loop c)⟩
  · rintro ⟨n, hn⟩ x γ
    obtain ⟨m, hm⟩ := exists_int_wind γ
    rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
    obtain ⟨k, hk⟩ := hn
    refine ⟨m * n, ?_⟩
    change ((((m * n : ℤ) : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (((wind γ : ℝ) : ℂ) * c : ℂ)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, hm]
    refine ⟨-(m * k), ?_⟩
    have hk' : (k : ℂ) * 2 = -c + n := by simpa using hk
    push_cast
    linear_combination (-(m : ℂ)) * hk'

/-- The class with value `1` on the loop once around the circle is integral. -/
theorem isIntegral_windingClass_one : (windingClass 1).IsIntegral :=
  (isIntegral_windingClass_iff 1).2 ⟨1, by simp⟩

/-- The class with value `1/2` on the loop once around the circle is not integral. -/
theorem not_isIntegral_windingClass_half : ¬ (windingClass (1 / 2)).IsIntegral := by
  rw [isIntegral_windingClass_iff]
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨k, hk⟩ := hn
  have h2 := congrArg Complex.re hk
  simp at h2
  have h3 : (4 * k + 2 * n : ℝ) = 1 := by linarith
  have h4 : (4 * k + 2 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- The class with the imaginary value `i` on the loop once around the circle is not integral. -/
theorem not_isIntegral_windingClass_I : ¬ (windingClass Complex.I).IsIntegral := by
  rw [isIntegral_windingClass_iff]
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨k, hk⟩ := hn
  have h2 := congrArg Complex.im hk
  simp at h2

/-- On the circle there is an integral class with a non-zero value. -/
theorem exists_isIntegral_toFun_ne_zero :
    ∃ ω : FirstCohomologyClass (AddCircle (1 : ℝ)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      ω.IsIntegral ∧ ∃ (x : AddCircle (1 : ℝ)) (γ : Path x x), ω.toFun γ ≠ 0 := by
  refine ⟨windingClass 1, isIntegral_windingClass_one, 0, loop, ?_⟩
  rw [windingClass_loop, Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have h3 : k * 2 = 1 := by exact_mod_cast hk
  omega

/-- On the circle there is a class that is not integral. -/
theorem exists_not_isIntegral :
    ∃ ω : FirstCohomologyClass (AddCircle (1 : ℝ)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      ¬ ω.IsIntegral :=
  ⟨windingClass (1 / 2), not_isIntegral_windingClass_half⟩

end Integral

section Relative

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- A relative class is integral exactly when its restriction is. -/
theorem relative_isIntegral_iff {S : Set X}
    (ω : Relative X S (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ω.IsIntegral ↔ ω.toFirstCohomologyClass.IsIntegral :=
  Iff.rfl

/-- An integral relative class has integral values on the loops at its base points. -/
theorem relative_onPath_loop_mem_of_isIntegral {S : Set X}
    (ω : Relative X S (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (h : ω.IsIntegral) {x : X}
    (hx : x ∈ S) (γ : Path x x) :
    ω.onPath hx hx γ ∈ range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [ω.onPath_loop hx γ]
  exact h x γ

/-- A relative class vanishes on the constant path at a base point. -/
theorem relative_onPath_refl {S : Set X} (ω : Relative X S A) {x : X} (hx : x ∈ S) :
    ω.onPath hx hx (Path.refl x) = 0 := by
  rw [ω.onPath_loop hx, toFun_refl]

/-- A relative class takes opposite values on a path between base points and on its reverse. -/
theorem relative_onPath_symm {S : Set X} (ω : Relative X S A) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (γ : Path x y) : ω.onPath hy hx γ.symm = -ω.onPath hx hy γ := by
  have h := ω.onPath_trans hx hy hx γ γ.symm
  rw [ω.onPath_loop hx, ω.homotopic (Path.Homotopic.trans_symm γ), toFun_refl] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The values of a relative class on the paths between base points are homotopy invariant:
this follows from additivity and from the homotopy invariance of the restriction. -/
theorem relative_onPath_homotopic {S : Set X} (ω : Relative X S A) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) {γ γ' : Path x y} (h : γ.Homotopic γ') :
    ω.onPath hx hy γ = ω.onPath hx hy γ' := by
  have h1 := ω.onPath_trans hx hy hx γ γ'.symm
  rw [ω.onPath_loop hx, ω.homotopic (Path.Homotopic.hcomp h (Path.Homotopic.refl γ'.symm)),
    ω.homotopic (Path.Homotopic.trans_symm γ'), toFun_refl, relative_onPath_symm] at h1
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1.symm)

/-- With one base point a relative class is its restriction: `H¹(X, x₀; A) = H¹(X; A)`. -/
theorem relative_restrict_bijective_singleton (x₀ : X) :
    Function.Bijective
      (Relative.toFirstCohomologyClass : Relative X {x₀} A → FirstCohomologyClass X A) := by
  constructor
  · rintro ⟨ω, f, h₂, h₃⟩ ⟨ω', f', h₂', h₃'⟩ h
    obtain rfl : ω = ω' := h
    have hf : @f = @f' := by
      funext x y hx hy γ
      obtain rfl : x = x₀ := hx
      obtain rfl : y = x := hy
      exact (h₃ _ γ).trans (h₃' _ γ).symm
    subst hf
    rfl
  · intro ω
    refine ⟨⟨ω, @fun x y hx hy γ => ω.toFun (γ.cast rfl ((show x = x₀ from hx).trans
      (show y = x₀ from hy).symm)), ?_, ?_⟩, rfl⟩
    · intro x y z hx hy hz γ γ'
      obtain rfl : x = x₀ := hx
      obtain rfl : y = x := hy
      obtain rfl : z = y := hz
      exact ω.trans γ γ'
    · intro x hx γ
      rfl

/-- Without base points a relative class is its restriction: `H¹(X, ∅; A) = H¹(X; A)`. -/
theorem relative_restrict_bijective_empty :
    Function.Bijective
      (Relative.toFirstCohomologyClass : Relative X ∅ A → FirstCohomologyClass X A) := by
  constructor
  · rintro ⟨ω, f, h₂, h₃⟩ ⟨ω', f', h₂', h₃'⟩ h
    obtain rfl : ω = ω' := h
    have hf : @f = @f' := by
      funext x y hx
      exact hx.elim
    subst hf
    rfl
  · intro ω
    exact ⟨⟨ω, fun hx => hx.elim, fun hx => hx.elim, fun hx => hx.elim⟩, rfl⟩

/-- Every class is the restriction of a relative class, whatever the base points: the
restriction `H¹(X, S; A) → H¹(X; A)` is onto. -/
theorem relative_restrict_surjective (S : Set X) :
    Function.Surjective
      (Relative.toFirstCohomologyClass : Relative X S A → FirstCohomologyClass X A) := by
  intro ω
  have cancel : ∀ {a b c : X} (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient b c),
      P.symm.trans (P.trans Q) = Q := by
    intro a b c P Q
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let r : X → X := fun x => Quotient.out (Quotient.mk (pathSetoid X) x)
  have hr : ∀ x, Joined (r x) x := fun x =>
    @Quotient.exact X (pathSetoid X) _ _ (Quotient.out_eq (Quotient.mk (pathSetoid X) x))
  let p : ∀ x, Path (r x) x := fun x => (hr x).somePath
  have hrr : ∀ {x y : X}, Path x y → r x = r y := fun γ =>
    congrArg Quotient.out (@Quotient.sound X (pathSetoid X) _ _ ⟨γ⟩)
  have cast_congr : ∀ {a b : X} (h : a = b) {δ δ' : Path a b}, δ.Homotopic δ' →
      ω.toFun (δ.cast rfl h) = ω.toFun (δ'.cast rfl h) := by
    intro a b h δ δ' hδ
    subst h
    exact ω.homotopic hδ
  have cast_trans : ∀ {a b c : X} (hab : a = b) (hbc : b = c) (L : Path a b) (L' : Path b c),
      ω.toFun ((L.trans L').cast rfl (hab.trans hbc)) =
        ω.toFun (L.cast rfl hab) + ω.toFun (L'.cast rfl hbc) := by
    intro a b c hab hbc L L'
    subst hab
    subst hbc
    exact ω.trans L L'
  refine ⟨⟨ω, @fun x y _ _ γ =>
    ω.toFun ((((p x).trans γ).trans (p y).symm).cast rfl (hrr γ)), ?_, ?_⟩, rfl⟩
  · intro x y z hx hy hz γ γ'
    rw [← cast_trans (hrr γ) (hrr γ')]
    apply cast_congr
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, cancel]
  · intro x hx γ
    have h := ω.conj (p x).symm γ
    rw [Path.symm_symm] at h
    exact h

/-- A relative class changed by a function `φ` on the points: the value on a path from `x` to
`y` between base points grows by `φ y - φ x`, and the restriction stays. -/
def relativeTwist {S : Set X} (ω : Relative X S A) (φ : X → A) : Relative X S A where
  toFirstCohomologyClass := ω.toFirstCohomologyClass
  onPath := @fun x y hx hy γ => ω.onPath hx hy γ + (φ y - φ x)
  onPath_trans hx hy hz γ γ' := by
    rw [ω.onPath_trans hx hy hz]
    abel
  onPath_loop hx γ := by rw [sub_self, add_zero, ω.onPath_loop hx]

/-- Changing a relative class by a function on the points keeps its restriction, hence its
integrality: the values on the arcs between base points play no part. -/
theorem relativeTwist_isIntegral_iff {S : Set X}
    (ω : Relative X S (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (φ : X → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (relativeTwist ω φ).IsIntegral ↔ ω.IsIntegral :=
  Iff.rfl

/-- With two base points joined by a path a relative class is more than its restriction: two
relative classes with the same restriction that differ, when the group of values is not
trivial. -/
theorem exists_relative_ne_of_restrict_eq [Nontrivial A] {S : Set X} {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) (γ : Path x y) (ω : Relative X S A) :
    ∃ ω' : Relative X S A, ω'.toFirstCohomologyClass = ω.toFirstCohomologyClass ∧ ω' ≠ ω := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨relativeTwist ω fun z => if z = y then a else 0, rfl, fun h => ha ?_⟩
  have h1 := congrArg (fun ω'' : Relative X S A => ω''.onPath hx hy γ) h
  simp only [relativeTwist, if_neg hxy, sub_zero] at h1
  exact add_eq_left.1 h1

/-- The relative class on the circle `ℝ/ℤ`, for any set `S` of base points, whose restriction is
the class with value `c` on the loop once around: a path between base points whose lift to the
line moves by `a` has value `a c`, read in `ℂ/2ℤ`. -/
noncomputable def relativeWindingClass (S : Set (AddCircle (1 : ℝ))) (c : ℂ) :
    Relative (AddCircle (1 : ℝ)) S (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFirstCohomologyClass := windingClass c
  onPath _ _ γ := ((wind γ * c : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  onPath_trans _ _ _ γ γ' := by
    rw [wind_trans, Complex.ofReal_add, add_mul]
    rfl
  onPath_loop _ _ := rfl

/-- The relative class on the circle whose restriction has the value `c` on the loop once around
is integral exactly when `c` is an integer modulo `2`, whatever the base points are. -/
theorem isIntegral_relativeWindingClass_iff (S : Set (AddCircle (1 : ℝ))) (c : ℂ) :
    (relativeWindingClass S c).IsIntegral ↔
      ∃ n : ℤ, ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = c :=
  isIntegral_windingClass_iff c

/-- The arc of the circle from `0` to `1/2`. -/
noncomputable def halfArc : Path (0 : AddCircle (1 : ℝ)) (((1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) where
  toFun t := (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := cov.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

theorem wind_halfArc : wind halfArc = 1 / 2 := by
  have h0 : (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := rfl
  have key : (fun t : I => (t : ℝ) / 2) = cov.liftPath halfArc 0 (halfArc.source.trans h0) := by
    refine (cov.eq_liftPath_iff (halfArc.source.trans h0)).mpr ⟨by fun_prop, rfl, by simp⟩
  have h1 := congr_fun key 1
  rw [wind_eq halfArc h0, ← h1]
  norm_num

/-- On the arc from `0` to `1/2` the relative class with value `c` on the loop once around
has the value `c / 2`. -/
theorem relativeWindingClass_onPath_halfArc (S : Set (AddCircle (1 : ℝ))) (c : ℂ)
    (h0 : (0 : AddCircle (1 : ℝ)) ∈ S) (h1 : (((1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) ∈ S) :
    (relativeWindingClass S c).onPath h0 h1 halfArc =
      ((c / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  change (((wind halfArc : ℝ) : ℂ) * c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
  rw [wind_halfArc]
  congr 1
  push_cast
  ring

/-- The values on paths and on loops have the same sign: on the circle, with all points as base
points, a relative class has the value `1/4` on each of two arcs that make up a loop, and its
restriction has the value `1/2` on this loop. -/
theorem exists_relative_onPath_arcs :
    ∃ (ω : Relative (AddCircle (1 : ℝ)) univ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (y : AddCircle (1 : ℝ)) (γ : Path 0 y) (γ' : Path y 0),
      ω.onPath (mem_univ _) (mem_univ _) γ =
          ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
        ω.onPath (mem_univ _) (mem_univ _) γ' =
          ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
        ω.toFun (γ.trans γ') = ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have hw : wind (halfArc.symm.trans loop) = 1 / 2 := by
    rw [wind_trans, wind_symm, wind_halfArc, wind_loop]
    norm_num
  refine ⟨relativeWindingClass univ (1 / 2), _, halfArc, halfArc.symm.trans loop, ?_, ?_, ?_⟩
  · rw [relativeWindingClass_onPath_halfArc]
    norm_num
  · change ((wind (halfArc.symm.trans loop) * (1 / 2) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
    rw [hw]
    norm_num
  · change ((wind (halfArc.trans (halfArc.symm.trans loop)) * (1 / 2) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = _
    rw [wind_trans, hw, wind_halfArc]
    norm_num

/-- Integrality of a relative class is read on its restriction alone: on the circle with the
base points `0` and `1/2` there is an integral relative class whose value on an arc between the
two base points is not an integer modulo `2`. -/
theorem exists_relative_isIntegral_onPath_not_mem :
    ∃ (S : Set (AddCircle (1 : ℝ)))
      (ω : Relative (AddCircle (1 : ℝ)) S (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))),
      ω.IsIntegral ∧ ∃ (x y : AddCircle (1 : ℝ)) (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y),
        ω.onPath hx hy γ ∉
          range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine ⟨univ, relativeWindingClass univ 1, (isIntegral_relativeWindingClass_iff univ 1).2
    ⟨1, by simp⟩, 0, _, mem_univ _, mem_univ _, halfArc, ?_⟩
  rw [relativeWindingClass_onPath_halfArc]
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨k, hk⟩ := hn
  have h2 := congrArg Complex.re hk
  simp at h2
  have h3 : (4 * k + 2 * n : ℝ) = 1 := by linarith
  have h4 : (4 * k + 2 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- A relative class on the circle that is not integral, for any base points: its restriction
has the value `1/2` on the loop once around. -/
theorem not_isIntegral_relativeWindingClass_half (S : Set (AddCircle (1 : ℝ))) :
    ¬ (relativeWindingClass S (1 / 2)).IsIntegral :=
  not_isIntegral_windingClass_half

end Relative

end FirstCohomologyClass.Sanity

namespace FirstCohomologyClass.Sanity

open Set unitInterval

/-- On a constant circle a class takes the value `0`. -/
theorem evalLoop_const {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
    (ω : FirstCohomologyClass X A) (x : X) : ω.evalLoop (ContinuousMap.const Circle x) = 0 := by
  refine Eq.trans ?_ (toFun_refl ω x)
  exact congrArg ω.toFun (Path.ext rfl)

/-- The standard identification of the unit circle with `ℝ/ℤ`. -/
noncomputable def standardCircle : C(Circle, AddCircle (1 : ℝ)) :=
  ⟨(AddCircle.homeomorphCircle one_ne_zero).symm, Homeomorph.continuous _⟩

/-- The value on the unit circle, run counterclockwise, of the class with value `c` on the loop
once around is `c`: the circle is run once, and in the positive direction. -/
theorem evalLoop_standardCircle (c : ℂ) :
    (windingClass c).evalLoop standardCircle = (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have hpt : ∀ t : ℝ, (AddCircle.homeomorphCircle one_ne_zero).symm
      (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
    intro t
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  unfold FirstCohomologyClass.evalLoop
  set γ : Path (standardCircle 1) (standardCircle 1) := Path.mk _ _ _ with hγ
  have h1 : standardCircle 1 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← hpt 0, mul_zero, Circle.exp_zero]
    rfl
  have key : (fun t : I => (t : ℝ)) = cov.liftPath γ 0 (γ.source.trans h1) := by
    refine (cov.eq_liftPath_iff (γ.source.trans h1)).mpr ⟨continuous_subtype_val, ?_, rfl⟩
    funext t
    exact (hpt t).symm
  have hw : wind γ = 1 := by
    rw [wind_eq γ h1, ← congr_fun key 1]
    norm_num
  change (((wind γ : ℝ) : ℂ) * c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = c
  rw [hw, Complex.ofReal_one, one_mul]

end FirstCohomologyClass.Sanity

namespace FirstCohomologyClass.Sanity

open Set unitInterval

section Meridian

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- The loop that runs once around the unit circle, counterclockwise from `1`. -/
noncomputable def once : Path (1 : Circle) 1 :=
  ⟨⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩, by simp, by simp⟩

/-- The value on a circle is the value on the loop that runs it once, counterclockwise from the
image of `1`. -/
theorem evalLoop_eq_toFun (ω : FirstCohomologyClass X A) (γ : C(Circle, X)) :
    ω.evalLoop γ = ω.toFun (once.map γ.continuous) := rfl

/-- Homotopic circles have the same value, also when the image of `1` moves. -/
theorem evalLoop_eq_of_homotopic (ω : FirstCohomologyClass X A) {γ γ' : C(Circle, X)}
    (h : γ.Homotopic γ') : ω.evalLoop γ = ω.evalLoop γ' := by
  obtain ⟨H⟩ := h
  exact toFun_eq_of_free_homotopy ω (H.evalAt 1) (Path.Homotopic.map_trans_evalAt H once)

/-- A circle run the other way has the opposite value. -/
theorem evalLoop_comp_inv (ω : FirstCohomologyClass X A) (γ : C(Circle, X)) :
    ω.evalLoop (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩) = -ω.evalLoop γ := by
  have key : ∀ {x y : X} (p : Path x x) (q : Path y y), x = y → (∀ t, p t = q t) →
      ω.toFun p = ω.toFun q := by
    rintro x _ p q rfl h
    rw [Path.ext (funext h)]
  rw [evalLoop_eq_toFun, evalLoop_eq_toFun, ← toFun_symm]
  refine key _ _ (congrArg γ inv_one) fun t => congrArg γ ?_
  show (Circle.exp (2 * Real.pi * t))⁻¹ = Circle.exp (2 * Real.pi * (σ t : I))
  rw [← Circle.exp_neg, coe_symm_eq, mul_sub, mul_one, ← neg_add_eq_sub, Circle.exp_add_two_pi]

/-- The complement of the vertical axis in `ℂ × ℝ`. -/
abbrev AxisComplement : Type := {p : ℂ × ℝ // p.1 ≠ 0}

/-- The horizontal circle with centre `(a, s)` and radius `|r|`, run counterclockwise for `0 < r`:
the boundary of a disc, which crosses the axis, upwards and once, exactly when `‖a‖ < |r|`. -/
noncomputable def horizontalCircle (a : ℂ) (r s : ℝ) (h : |r| ≠ ‖a‖) : C(Circle, AxisComplement) :=
  ⟨fun z => ⟨(a + r * z, s), fun h0 => h (by
    have h1 : ‖a‖ = ‖(r : ℂ) * z‖ := by rw [← norm_neg a, neg_eq_of_add_eq_zero_right h0]
    rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs])⟩, by fun_prop⟩

/-- The direction of a point of the complement of the axis, seen from the axis. -/
noncomputable def direction : C(AxisComplement, Circle) :=
  ⟨fun p => ⟨p.1.1 / ‖p.1.1‖, by simp [Submonoid.unitSphere, p.2]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (by fun_prop : Continuous fun p : AxisComplement => p.1.1).div (by fun_prop)
      fun p => by simpa using p.2⟩

/-- The class of the complement of the axis with the value `c` on the loops that run once around
it: the value of a loop is that of the class `windingClass c` on the loop of its directions. -/
noncomputable def axisClass (c : ℂ) :
    FirstCohomologyClass AxisComplement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun δ := (windingClass c).toFun (δ.map (standardCircle.comp direction).continuous)
  homotopic h := (windingClass c).homotopic (h.map (standardCircle.comp direction))
  trans γ γ' := by rw [Path.map_trans, (windingClass c).trans]
  conj p γ := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact (windingClass c).conj _ _

theorem evalLoop_axisClass (c : ℂ) (γ : C(Circle, AxisComplement)) :
    (axisClass c).evalLoop γ = (windingClass c).evalLoop ((standardCircle.comp direction).comp γ) :=
  rfl

/-- Horizontal circles whose discs cross the axis are homotopic. -/
theorem homotopic_horizontalCircle (a : ℂ) (r s : ℝ) (h : ‖a‖ < r) :
    (horizontalCircle a r s (h.trans_le (le_abs_self r)).ne').Homotopic
      (horizontalCircle 0 r s (by
        rw [norm_zero]; exact (abs_pos.2 ((norm_nonneg a).trans_lt h).ne').ne')) := by
  have hr : 0 < r := (norm_nonneg a).trans_lt h
  have hne : ∀ (t : I) (z : Circle), (1 - (t : ℝ)) * a + r * z ≠ 0 := fun t z h0 => by
    have h1 : ‖((1 - (t : ℝ) : ℝ) : ℂ) * a‖ = ‖(r : ℂ) * z‖ := by
      rw [← norm_neg]
      congr 1
      push_cast
      linear_combination -h0
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1
    nlinarith [t.2.1, t.2.2, norm_nonneg a]
  exact ⟨⟨⟨fun p => ⟨((1 - (p.1 : ℝ)) * a + r * p.2, s), hne p.1 p.2⟩, by fun_prop⟩,
    fun z => Subtype.ext (Prod.ext (by simp [horizontalCircle]) rfl),
    fun z => Subtype.ext (Prod.ext (by simp [horizontalCircle]) rfl)⟩⟩

/-- The colour of the axis, directed upwards, that the class induces is `c`: it is the value on every
meridian, the boundary of a disc that crosses the axis once and positively. -/
theorem evalLoop_meridian (c a : ℂ) (r s : ℝ) (h : ‖a‖ < r) :
    (axisClass c).evalLoop (horizontalCircle a r s (h.trans_le (le_abs_self r)).ne') =
      (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have hr : 0 < r := (norm_nonneg a).trans_lt h
  have e : (standardCircle.comp direction).comp (horizontalCircle 0 r s (by
      rw [norm_zero]; exact (abs_pos.2 hr.ne').ne')) = standardCircle := by
    refine ContinuousMap.ext fun z => congrArg standardCircle (Subtype.ext ?_)
    show (0 + (r : ℂ) * z) / (‖0 + (r : ℂ) * z‖ : ℝ) = z
    rw [zero_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  rw [evalLoop_eq_of_homotopic _ (homotopic_horizontalCircle a r s h), evalLoop_axisClass, e,
    evalLoop_standardCircle]

/-- A circle that bounds a disc off the axis has the value `0` for every class. -/
theorem evalLoop_of_disc (ω : FirstCohomologyClass AxisComplement A) (a : ℂ) (r s : ℝ)
    (h : |r| < ‖a‖) : ω.evalLoop (horizontalCircle a r s h.ne) = 0 := by
  have hne : ∀ (t : I) (z : Circle), a + (1 - (t : ℝ)) * r * z ≠ 0 := fun t z h0 => by
    have h1 : ‖a‖ = ‖(((1 - (t : ℝ)) * r : ℝ) : ℂ) * z‖ := by
      rw [← norm_neg a]
      congr 1
      push_cast
      linear_combination -h0
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1
    nlinarith [t.2.1, t.2.2, abs_nonneg r]
  have hH : (horizontalCircle a r s h.ne).Homotopic
      (ContinuousMap.const Circle ⟨(a, s), fun h0 => by
        rw [show a = 0 from h0, norm_zero] at h
        exact (abs_nonneg r).not_gt h⟩) :=
    ⟨⟨⟨fun p => ⟨(a + (1 - (p.1 : ℝ)) * r * p.2, s), hne p.1 p.2⟩, by fun_prop⟩,
      fun z => Subtype.ext (Prod.ext (by simp [horizontalCircle]) rfl),
      fun z => Subtype.ext (Prod.ext (by simp) rfl)⟩⟩
  rw [evalLoop_eq_of_homotopic ω hH, evalLoop_const]

end Meridian

end FirstCohomologyClass.Sanity
