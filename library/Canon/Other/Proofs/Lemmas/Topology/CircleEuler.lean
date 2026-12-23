import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Euler characteristic by integer functions and maps to the circle

For a space the rank of the group of integer valued continuous functions, less the rank of the
group of maps to the circle modulo those with a real lift, is a substitute for the Euler
characteristic that needs no triangulation. It is subadditive for two closed pieces and additive
when they meet in finitely many points.
-/

noncomputable section

open Set Function
open scoped Real Cardinal

namespace Canon.CircleMaps

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Real functions, sent to the maps to the circle of which they are lifts. -/
def expMap : C(X, ℝ) →+ Additive C(X, Circle) where
  toFun θ := Additive.ofMul ((Circle.exp : C(ℝ, Circle)).comp θ)
  map_zero' := congrArg Additive.ofMul (ContinuousMap.ext fun _ => Circle.exp_zero)
  map_add' θ η := congrArg Additive.ofMul (ContinuousMap.ext fun x => Circle.exp_add (θ x) (η x))

variable (X) in
/-- Maps to the circle modulo those with a real lift. -/
abbrev CircleClasses : Type := Additive C(X, Circle) ⧸ (expMap X).range

/-- The class of a map to the circle. -/
def circleClass (f : C(X, Circle)) : CircleClasses X := QuotientAddGroup.mk (Additive.ofMul f)

lemma circleClass_surjective : Surjective (circleClass (X := X)) := fun u => by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨f.toMul, rfl⟩

/-- A class is zero just when the map has a real lift. -/
lemma circleClass_eq_zero_iff (f : C(X, Circle)) :
    circleClass f = 0 ↔ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  refine (QuotientAddGroup.eq_zero_iff _).trans ⟨fun ⟨θ, h⟩ => ⟨θ, fun x => ?_⟩,
    fun ⟨θ, h⟩ => ⟨θ, congrArg Additive.ofMul (ContinuousMap.ext h)⟩⟩
  exact DFunLike.congr_fun (congrArg Additive.toMul h) x

/-- Classes agree just when the maps differ by a map with a real lift. -/
lemma circleClass_eq_iff (f g : C(X, Circle)) :
    circleClass f = circleClass g ↔ ∃ θ : C(X, ℝ), ∀ x, f x * Circle.exp (θ x) = g x := by
  rw [eq_comm, ← sub_eq_zero, show circleClass g - circleClass f = circleClass (g / f) from rfl,
    circleClass_eq_zero_iff]
  refine exists_congr fun θ => forall_congr' fun x => ?_
  rw [ContinuousMap.div_apply, eq_div_iff_mul_eq', mul_comm]

/-- Pulling classes back along a map. -/
def classesPullback (φ : C(X, Y)) : CircleClasses Y →+ CircleClasses X :=
  QuotientAddGroup.map _ _ (MonoidHom.toAdditive (ContinuousMap.compMonoidHom' φ)) fun _ ⟨θ, h⟩ =>
    ⟨θ.comp φ, by rw [← h]; rfl⟩

@[simp] lemma classesPullback_circleClass (φ : C(X, Y)) (f : C(Y, Circle)) :
    classesPullback φ (circleClass f) = circleClass (f.comp φ) :=
  rfl

/-- Pulling integer functions back along a map. -/
def intPullback (φ : C(X, Y)) : C(Y, ℤ) →+ C(X, ℤ) := ContinuousMap.compAddMonoidHom' φ

@[simp] lemma intPullback_apply (φ : C(X, Y)) (a : C(Y, ℤ)) (x : X) :
    intPullback φ a x = a (φ x) :=
  rfl

variable (X) in
/-- `χ` is the rank of integer functions on `X` less the rank of maps to the circle modulo those
with a lift, both finite. -/
def HasCircleEuler (χ : ℤ) : Prop :=
  ∃ h₀ h₁ : ℕ, Module.rank ℤ C(X, ℤ) = h₀ ∧ Module.rank ℤ (CircleClasses X) = h₁ ∧ χ = h₀ - h₁

lemma HasCircleEuler.eq {χ χ' : ℤ} (h : HasCircleEuler X χ) (h' : HasCircleEuler X χ') :
    χ = χ' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  obtain rfl : a = a' := Nat.cast_injective (ha.symm.trans ha')
  obtain rfl : b = b' := Nat.cast_injective (hb.symm.trans hb')
  rfl

/-- A homeomorphism identifies the integer functions of the two spaces. -/
def intPullbackEquiv (e : X ≃ₜ Y) : C(Y, ℤ) ≃+ C(X, ℤ) :=
  { intPullback (e : C(X, Y)) with
    invFun := intPullback (e.symm : C(Y, X))
    left_inv := fun u => by ext; simp
    right_inv := fun u => by ext; simp }

/-- The characteristic is that of any homeomorphic space. -/
lemma HasCircleEuler.of_homeomorph {χ : ℤ} (h : HasCircleEuler X χ) (e : X ≃ₜ Y) :
    HasCircleEuler Y χ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  let e₁ : CircleClasses Y ≃+ CircleClasses X :=
    { classesPullback (e : C(X, Y)) with
      invFun := classesPullback (e.symm : C(Y, X))
      left_inv := fun u => by
        obtain ⟨f, rfl⟩ := circleClass_surjective u
        show classesPullback _ (classesPullback _ (circleClass f)) = _
        simp only [classesPullback_circleClass]
        congr 1; ext; simp
      right_inv := fun u => by
        obtain ⟨f, rfl⟩ := circleClass_surjective u
        show classesPullback _ (classesPullback _ (circleClass f)) = _
        simp only [classesPullback_circleClass]
        congr 1; ext; simp }
  exact ⟨a, b, (intPullbackEquiv e).toIntLinearEquiv.rank_eq.trans ha,
    e₁.toIntLinearEquiv.rank_eq.trans hb, rfl⟩

/-! ### Ranks along an exact sequence -/

section Rank

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- In an exact sequence the rank in the middle is the sum of the ranks of the two images. -/
lemma rank_eq_of_exact (f : A →+ B) (g : B →+ C) (h : Exact f g) :
    Module.rank ℤ B = Module.rank ℤ (LinearMap.range f.toIntLinearMap) +
      Module.rank ℤ (LinearMap.range g.toIntLinearMap) := by
  rw [← g.toIntLinearMap.rank_range_add_rank_ker, LinearMap.exact_iff.1
    (show Exact f.toIntLinearMap g.toIntLinearMap from h), add_comm]

lemma rank_prod_int : Module.rank ℤ (A × B) = Module.rank ℤ A + Module.rank ℤ B := by
  rw [(LinearMap.snd ℤ A B).rank_eq_of_surjective Prod.snd_surjective, add_comm,
    LinearMap.ker_snd, (LinearEquiv.ofInjective (LinearMap.inl ℤ A B) LinearMap.inl_injective
      ).rank_eq]

lemma rank_range_of_injective' (f : A →+ B) (h : Injective f) :
    Module.rank ℤ (LinearMap.range f.toIntLinearMap) = Module.rank ℤ A :=
  ((LinearEquiv.ofInjective f.toIntLinearMap h).rank_eq).symm

end Rank

/-! ### Two closed pieces -/

/-- An integer valued continuous function, read from a real one with values in `2π ℤ`. -/
lemma exists_int_of_exp_eq_one (h : C(X, ℝ)) (h1 : ∀ x, Circle.exp (h x) = 1) :
    ∃ k : C(X, ℤ), ∀ x, h x = k x * (2 * π) := by
  choose k hk using fun x => Circle.exp_eq_one.1 (h1 x)
  refine ⟨⟨k, Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_⟩, hk⟩
  exact (h.continuous.div_const (2 * π)).congr fun x => by
    rw [hk x, mul_div_cancel_right₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]; rfl

/-- Functions on two closed pieces that agree where they meet form one function. -/
lemma exists_glue {Z : Type*} [TopologicalSpace Z] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (f : C(A, Z)) (g : C(B, Z))
    (h : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : C(X, Z), (∀ x : A, F x = f x) ∧ ∀ x : B, F x = g x := by
  classical
  let F : X → Z := fun x =>
    if hx : x ∈ A then f ⟨x, hx⟩ else g ⟨x, (hAB ▸ mem_univ x : x ∈ A ∪ B).resolve_left hx⟩
  have hFA : ∀ x : A, F x = f x := fun x => dif_pos x.2
  have hFB : ∀ x : B, F x = g x := fun ⟨x, hb⟩ => by
    by_cases hx : x ∈ A
    · exact (dif_pos hx).trans (h x hx hb)
    · exact dif_neg hx
  refine ⟨⟨F, ?_⟩, hFA, hFB⟩
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
    rw [continuousOn_iff_continuous_domRestrict]
  · exact f.continuous.congr fun x => (hFA x).symm
  · exact g.continuous.congr fun x => (hFB x).symm

section Cover

variable {A B : Set X}

/-- The inclusion of the overlap in the first piece. -/
def inclLeft (A B : Set X) : C((A ∩ B : Set X), A) := ⟨fun x => ⟨x, x.2.1⟩, by fun_prop⟩

/-- The inclusion of the overlap in the second piece. -/
def inclRight (A B : Set X) : C((A ∩ B : Set X), B) := ⟨fun x => ⟨x, x.2.2⟩, by fun_prop⟩

/-- The inclusion of a subset. -/
def inclSet (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The difference on the overlap of integer functions on the two pieces. -/
def intDiff (A B : Set X) : C(A, ℤ) × C(B, ℤ) →+ C((A ∩ B : Set X), ℤ) :=
  (intPullback (inclLeft A B)).comp (AddMonoidHom.fst C(A, ℤ) C(B, ℤ)) -
    (intPullback (inclRight A B)).comp (AddMonoidHom.snd C(A, ℤ) C(B, ℤ))

/-- The classes of the restrictions to the two pieces. -/
def classRestrict (A B : Set X) : CircleClasses X →+ CircleClasses A × CircleClasses B :=
  (classesPullback (inclSet A)).prod (classesPullback (inclSet B))

/-- Integer functions with the same difference on the overlap, as lifts on the two pieces. -/
def liftPairs (A B : Set X) : AddSubgroup (C(A, ℝ) × C(B, ℝ) × C((A ∩ B : Set X), ℤ)) where
  carrier := {p | ∀ x, p.1 (inclLeft A B x) - p.2.1 (inclRight A B x) = p.2.2 x * (2 * π)}
  add_mem' {p q} hp hq x := by
    simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, Int.cast_add, add_mul]
    linear_combination hp x + hq x
  zero_mem' x := by simp
  neg_mem' {p} hp x := by
    simp only [Prod.fst_neg, Prod.snd_neg, ContinuousMap.neg_apply, Int.cast_neg, neg_mul]
    linear_combination -(hp x)

/-- The maps of the sequence of two closed pieces: the connecting map is exact at both sides. -/
lemma exists_connectingMap [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) :
    ∃ δ : C((A ∩ B : Set X), ℤ) →+ CircleClasses X,
      Exact (intDiff A B) δ ∧ Exact δ (classRestrict A B) := by
  classical
  have hglue : ∀ p : liftPairs A B, ∃ F : C(X, Circle),
      (∀ x : A, F x = Circle.exp (p.1.1 x)) ∧ ∀ x : B, F x = Circle.exp (p.1.2.1 x) := fun p =>
    exists_glue hA hB hAB (Circle.exp.comp p.1.1) (Circle.exp.comp p.1.2.1) fun x ha hb => by
      have h : p.1.1 ⟨x, ha⟩ - p.1.2.1 ⟨x, hb⟩ = p.1.2.2 ⟨x, ha, hb⟩ * (2 * π) := p.2 ⟨x, ha, hb⟩
      show Circle.exp (p.1.1 ⟨x, ha⟩) = Circle.exp (p.1.2.1 ⟨x, hb⟩)
      rw [sub_eq_iff_eq_add'.1 h, Circle.exp_add, Circle.exp_eq_one.2 ⟨_, rfl⟩, mul_one]
  choose F hFA hFB using hglue
  have hcases : ∀ x, x ∈ A ∨ x ∈ B := fun x => (hAB ▸ mem_univ x : x ∈ A ∪ B)
  let δ' : liftPairs A B →+ CircleClasses X := AddMonoidHom.mk' (fun p => circleClass (F p))
    fun p q => congrArg circleClass <| ContinuousMap.ext fun x => by
      rcases hcases x with hx | hx
      · simp [hFA _ ⟨x, hx⟩, Circle.exp_add]
      · simp [hFB _ ⟨x, hx⟩, Circle.exp_add]
  let proj : liftPairs A B →+ C((A ∩ B : Set X), ℤ) :=
    ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)).comp (liftPairs A B).subtype
  have hproj : Surjective proj := fun k => by
    obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB)
      (⟨fun x => (k x : ℝ) * (2 * π), by fun_prop⟩ : C((A ∩ B : Set X), ℝ))
    refine ⟨⟨(Φ.comp (inclSet A), 0, k), fun x => ?_⟩, rfl⟩
    rw [ContinuousMap.zero_apply, sub_zero]
    exact DFunLike.congr_fun hΦ x
  -- pairs with zero difference glue to a lift
  have hker : proj.ker ≤ δ'.ker := fun p hp => by
    obtain ⟨Θ, hΘA, hΘB⟩ := exists_glue hA hB hAB p.1.1 p.1.2.1 fun x ha hb => by
      have h : p.1.1 ⟨x, ha⟩ - p.1.2.1 ⟨x, hb⟩ = p.1.2.2 ⟨x, ha, hb⟩ * (2 * π) := p.2 ⟨x, ha, hb⟩
      rw [show p.1.2.2 = 0 from hp, ContinuousMap.zero_apply, Int.cast_zero, zero_mul] at h
      exact sub_eq_zero.1 h
    refine (circleClass_eq_zero_iff _).2 ⟨Θ, fun x => ?_⟩
    rcases hcases x with hx | hx
    · rw [hΘA ⟨x, hx⟩, hFA p ⟨x, hx⟩]
    · rw [hΘB ⟨x, hx⟩, hFB p ⟨x, hx⟩]
  let δ := proj.liftOfSurjective hproj ⟨δ', hker⟩
  have hδ : ∀ p, δ (proj p) = δ' p := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨δ, fun k => ?_, fun u => ?_⟩
  · obtain ⟨p, rfl⟩ := hproj k
    rw [hδ]
    constructor
    · intro h
      obtain ⟨Θ, hΘ⟩ := (circleClass_eq_zero_iff _).1 h
      obtain ⟨a, ha⟩ := exists_int_of_exp_eq_one (p.1.1 - Θ.comp (inclSet A)) fun x => by
        simp [Circle.exp_sub, inclSet, hΘ, hFA]
      obtain ⟨b, hb⟩ := exists_int_of_exp_eq_one (p.1.2.1 - Θ.comp (inclSet B)) fun x => by
        simp [Circle.exp_sub, inclSet, hΘ, hFB]
      refine ⟨(a, b), ContinuousMap.ext fun x => ?_⟩
      have ha' : p.1.1 (inclLeft A B x) - Θ x = a (inclLeft A B x) * (2 * π) := ha _
      have hb' : p.1.2.1 (inclRight A B x) - Θ x = b (inclRight A B x) * (2 * π) := hb _
      show a (inclLeft A B x) - b (inclRight A B x) = p.1.2.2 x
      have h' : ((a (inclLeft A B x) - b (inclRight A B x) : ℤ) : ℝ) = p.1.2.2 x :=
        mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by
          push_cast; linear_combination p.2 x - ha' + hb')
      exact_mod_cast h'
    · rintro ⟨⟨a, b⟩, h⟩
      let q : liftPairs A B := ⟨(⟨fun x => (a x : ℝ) * (2 * π), by fun_prop⟩,
        ⟨fun x => (b x : ℝ) * (2 * π), by fun_prop⟩, proj p), fun x => by
          have hx : a (inclLeft A B x) - b (inclRight A B x) = proj p x := DFunLike.congr_fun h x
          simp only [← hx, ContinuousMap.coe_mk]
          push_cast; ring⟩
      rw [← hδ p, show proj p = proj q from rfl, hδ q]
      refine (circleClass_eq_zero_iff _).2 ⟨0, fun x => ?_⟩
      rcases hcases x with hx | hx
      · rw [hFA q ⟨x, hx⟩]; simp [q, Circle.exp_eq_one.2 ⟨_, rfl⟩]
      · rw [hFB q ⟨x, hx⟩]; simp [q, Circle.exp_eq_one.2 ⟨_, rfl⟩]
  · obtain ⟨f, rfl⟩ := circleClass_surjective u
    constructor
    · intro h
      obtain ⟨θA, hθA⟩ := (circleClass_eq_zero_iff _).1 (congrArg Prod.fst h)
      obtain ⟨θB, hθB⟩ := (circleClass_eq_zero_iff _).1 (congrArg Prod.snd h)
      obtain ⟨k, hk⟩ := exists_int_of_exp_eq_one
        (θA.comp (inclLeft A B) - θB.comp (inclRight A B)) fun x => by
          simp [Circle.exp_sub, hθA, hθB, inclSet, inclLeft, inclRight]
      let q : liftPairs A B := ⟨(θA, θB, k), hk⟩
      refine ⟨proj q, (hδ q).trans (congrArg circleClass (ContinuousMap.ext fun x => ?_))⟩
      rcases hcases x with hx | hx
      · exact (hFA q ⟨x, hx⟩).trans (hθA ⟨x, hx⟩)
      · exact (hFB q ⟨x, hx⟩).trans (hθB ⟨x, hx⟩)
    · rintro ⟨k, hk⟩
      obtain ⟨p, rfl⟩ := hproj k
      rw [← hk, hδ]
      exact Prod.ext ((circleClass_eq_zero_iff _).2 ⟨p.1.1, fun x => (hFA p x).symm⟩)
        ((circleClass_eq_zero_iff _).2 ⟨p.1.2.1, fun x => (hFB p x).symm⟩)

/-- The sequence of two closed pieces, counted: there are numbers `r`, `s`, `t` and `v` by which
the ranks split. -/
lemma exists_ranks_of_cover [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) :
    ∃ r s t v : Cardinal.{0}, v ≤ Module.rank ℤ (CircleClasses (A ∩ B : Set X)) ∧
      Module.rank ℤ C(A, ℤ) + Module.rank ℤ C(B, ℤ) = Module.rank ℤ C(X, ℤ) + r ∧
      Module.rank ℤ C((A ∩ B : Set X), ℤ) = r + s ∧
      Module.rank ℤ (CircleClasses X) = s + t ∧
      Module.rank ℤ (CircleClasses A) + Module.rank ℤ (CircleClasses B) = t + v ∧
      (Surjective (classesPullback (inclLeft A B)) →
        v = Module.rank ℤ (CircleClasses (A ∩ B : Set X))) := by
  obtain ⟨δ, hδ₀, hδ₁⟩ := exists_connectingMap hA hB hAB
  set f₀ := (intPullback (inclSet A)).prod (intPullback (inclSet B)) with hf₀
  set g₀ := intDiff A B with hg₀
  set f₁ := classRestrict A B with hf₁
  let g₁ : CircleClasses A × CircleClasses B →+ CircleClasses (A ∩ B : Set X) :=
    (classesPullback (inclLeft A B)).comp (AddMonoidHom.fst (CircleClasses A) (CircleClasses B)) -
      (classesPullback (inclRight A B)).comp
        (AddMonoidHom.snd (CircleClasses A) (CircleClasses B))
  have hinj : Injective f₀ := (injective_iff_map_eq_zero _).2 fun u hu =>
    ContinuousMap.ext fun x => by
    rcases (hAB ▸ mem_univ x : x ∈ A ∪ B) with hx | hx
    · exact DFunLike.congr_fun (congrArg Prod.fst hu) ⟨x, hx⟩
    · exact DFunLike.congr_fun (congrArg Prod.snd hu) ⟨x, hx⟩
  have h₀ : Exact f₀ g₀ := by
    rintro ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨u, hua, hub⟩ := exists_glue hA hB hAB a b fun x ha hb =>
        sub_eq_zero.1 (DFunLike.congr_fun h ⟨x, ha, hb⟩)
      exact ⟨u, Prod.ext (ContinuousMap.ext hua) (ContinuousMap.ext hub)⟩
    · rintro ⟨u, hu⟩
      rw [← hu]
      exact ContinuousMap.ext fun x => sub_self _
  have h₁ : Exact f₁ g₁ := by
    rintro ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨fa, rfl⟩ := circleClass_surjective a
      obtain ⟨fb, rfl⟩ := circleClass_surjective b
      obtain ⟨η, hη⟩ := (circleClass_eq_iff _ _).1 (sub_eq_zero.1 h)
      obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB) η
      obtain ⟨u, hua, hub⟩ := exists_glue hA hB hAB
        (fa * Circle.exp.comp (H.comp (inclSet A))) fb fun x ha hb => by
          show fa ⟨x, ha⟩ * Circle.exp (H x) = fb ⟨x, hb⟩
          rw [show H x = η ⟨x, ha, hb⟩ from DFunLike.congr_fun hH ⟨x, ha, hb⟩]
          exact hη ⟨x, ha, hb⟩
      refine ⟨circleClass u, Prod.ext (Eq.symm ((circleClass_eq_iff _ _).2
        ⟨H.comp (inclSet A), fun x => (hua x).symm⟩))
        (congrArg circleClass (ContinuousMap.ext hub))⟩
    · rintro ⟨u, hu⟩
      rw [← hu]
      obtain ⟨f, rfl⟩ := circleClass_surjective u
      exact sub_self _
  refine ⟨_, Module.rank ℤ (LinearMap.range δ.toIntLinearMap),
    Module.rank ℤ (LinearMap.range f₁.toIntLinearMap),
    Module.rank ℤ (LinearMap.range g₁.toIntLinearMap), Submodule.rank_le _, ?_,
    rank_eq_of_exact g₀ δ hδ₀, rank_eq_of_exact δ f₁ hδ₁,
    rank_prod_int.symm.trans (rank_eq_of_exact f₁ g₁ h₁), fun hsurj => ?_⟩
  swap
  · have hg : Surjective g₁ := fun c => by
      obtain ⟨a, ha⟩ := hsurj c
      exact ⟨(a, 0), by simp [g₁, ha]⟩
    rw [LinearMap.range_eq_top.2 hg, rank_top]
  rw [← rank_prod_int, rank_eq_of_exact f₀ g₀ h₀, rank_range_of_injective' f₀ hinj]

/-- The sequence of two closed pieces in numbers, when two of the three have finite ranks. -/
lemma exists_nat_ranks_of_cover [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) {c : ℤ} (hc : HasCircleEuler (A ∩ B : Set X) c)
    (h : (∃ u, HasCircleEuler X u) ∨
      ((∃ a, HasCircleEuler A a) ∧ ∃ b, HasCircleEuler B b)) :
    ∃ (a b u : ℤ) (d : ℕ), HasCircleEuler A a ∧ HasCircleEuler B b ∧ HasCircleEuler X u ∧
      u + d = a + b - c ∧ (Module.rank ℤ (CircleClasses (A ∩ B : Set X)) = 0 → d = 0) ∧
      (Surjective (classesPullback (inclLeft A B)) → d = 0) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := hc
  obtain ⟨r, s, t, v, hv, e₀, e₁, e₂, e₃, e₄⟩ := exists_ranks_of_cover hA hB hAB
  rw [hc₀] at e₁
  rw [hc₁] at hv e₄
  obtain ⟨r, rfl⟩ := Cardinal.lt_aleph0.1
    ((self_le_add_right r s).trans_lt (e₁ ▸ Cardinal.natCast_lt_aleph0))
  obtain ⟨s, rfl⟩ := Cardinal.lt_aleph0.1
    ((self_le_add_left s _).trans_lt (e₁ ▸ Cardinal.natCast_lt_aleph0))
  obtain ⟨v, rfl⟩ := Cardinal.lt_aleph0.1 (hv.trans_lt Cardinal.natCast_lt_aleph0)
  have hfin : Module.rank ℤ C(X, ℤ) < ℵ₀ ∧ t < ℵ₀ := by
    rcases h with ⟨u, u₀, u₁, hu₀, hu₁, -⟩ | ⟨⟨a, a₀, a₁, ha₀, ha₁, -⟩, b, b₀, b₁, hb₀, hb₁, -⟩
    · exact ⟨hu₀ ▸ Cardinal.natCast_lt_aleph0,
        (self_le_add_left t _).trans_lt (e₂ ▸ hu₁ ▸ Cardinal.natCast_lt_aleph0)⟩
    · refine ⟨(self_le_add_right _ (r : Cardinal)).trans_lt ?_,
        (self_le_add_right t (v : Cardinal)).trans_lt ?_⟩
      · rw [← e₀, ha₀, hb₀]
        exact Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 Cardinal.natCast_lt_aleph0
      · rw [← e₃, ha₁, hb₁]
        exact Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 Cardinal.natCast_lt_aleph0
  obtain ⟨u₀, hu₀⟩ := Cardinal.lt_aleph0.1 hfin.1
  obtain ⟨t, rfl⟩ := Cardinal.lt_aleph0.1 hfin.2
  obtain ⟨u₁, hu₁⟩ : ∃ n : ℕ, Module.rank ℤ (CircleClasses X) = n := ⟨s + t, by simp [e₂]⟩
  rw [hu₀] at e₀
  obtain ⟨h₀a, h₀b⟩ := Cardinal.add_lt_aleph0_iff.1
    (e₀ ▸ Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 Cardinal.natCast_lt_aleph0)
  obtain ⟨h₁a, h₁b⟩ := Cardinal.add_lt_aleph0_iff.1
    (e₃ ▸ Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 Cardinal.natCast_lt_aleph0)
  obtain ⟨a₀, ha₀⟩ := Cardinal.lt_aleph0.1 h₀a
  obtain ⟨b₀, hb₀⟩ := Cardinal.lt_aleph0.1 h₀b
  obtain ⟨a₁, ha₁⟩ := Cardinal.lt_aleph0.1 h₁a
  obtain ⟨b₁, hb₁⟩ := Cardinal.lt_aleph0.1 h₁b
  rw [ha₀, hb₀] at e₀
  rw [ha₁, hb₁] at e₃
  rw [hu₁] at e₂
  norm_cast at e₀ e₁ e₂ e₃ hv
  refine ⟨_, _, _, c₁ - v, ⟨a₀, a₁, ha₀, ha₁, rfl⟩, ⟨b₀, b₁, hb₀, hb₁, rfl⟩,
    ⟨u₀, u₁, hu₀, hu₁, rfl⟩, by omega, fun h0 => ?_, fun hsurj => ?_⟩
  swap
  · have : v = c₁ := by exact_mod_cast e₄ hsurj
    omega
  have : c₁ = 0 := by exact_mod_cast hc₁.symm.trans h0
  omega

end Cover

/-! ### Values on simple spaces -/

/-- The empty space has characteristic zero. -/
lemma hasCircleEuler_of_isEmpty [IsEmpty X] : HasCircleEuler X 0 := by
  have : Subsingleton C(X, ℤ) := ⟨fun f g => ContinuousMap.ext isEmptyElim⟩
  have : Subsingleton C(X, Circle) := ⟨fun f g => ContinuousMap.ext isEmptyElim⟩
  have : Subsingleton (CircleClasses X) :=
    (circleClass_surjective (X := X)).subsingleton
  exact ⟨0, 0, by simp, by simp, rfl⟩

/-- A finite discrete space has as characteristic its number of points, and its maps to the circle
lift. -/
lemma hasCircleEuler_of_finite [Finite X] [T1Space X] :
    HasCircleEuler X (Nat.card X) ∧ Module.rank ℤ (CircleClasses X) = 0 := by
  have := Fintype.ofFinite X
  have : Subsingleton (CircleClasses X) := subsingleton_iff.2 fun u v => by
    have h : ∀ w : CircleClasses X, w = 0 := fun w => by
      obtain ⟨f, rfl⟩ := circleClass_surjective w
      exact (circleClass_eq_zero_iff f).2
        ⟨⟨fun x => (Circle.exp_surjective (f x)).choose, continuous_of_discreteTopology⟩,
          fun x => (Circle.exp_surjective (f x)).choose_spec⟩
    rw [h u, h v]
  let e : C(X, ℤ) ≃+ (X → ℤ) :=
    { toFun := fun f => f
      invFun := fun g => ⟨g, continuous_of_discreteTopology⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have h0 : Module.rank ℤ (CircleClasses X) = 0 := rank_subsingleton' ℤ _
  exact ⟨⟨Nat.card X, 0, by rw [e.toIntLinearEquiv.rank_eq, rank_fun', Nat.card_eq_fintype_card],
    by simp, by simp⟩, h0⟩

/-- A space that can be contracted to a point has characteristic one. -/
lemma hasCircleEuler_of_contractibleSpace [ContractibleSpace X] : HasCircleEuler X 1 := by
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  obtain ⟨H⟩ := hy.symm
  have : Subsingleton (CircleClasses X) := subsingleton_iff.2 fun u v => by
    have h : ∀ w : CircleClasses X, w = 0 := fun w => by
      obtain ⟨f, rfl⟩ := circleClass_surjective w
      obtain ⟨a, ha⟩ := Circle.exp_surjective (f y)
      have h0 : ∀ x, (f.comp H.toContinuousMap) (0, x) =
          Circle.exp (ContinuousMap.const X a x) := fun x => by simp [ha]
      let L := Circle.isCoveringMap_exp.liftHomotopy (f.comp H.toContinuousMap) (.const X a) h0
      refine (circleClass_eq_zero_iff f).2 ⟨L.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_⟩
      exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ h0) (1, x)).trans
        (congrArg f (H.apply_one x))
    rw [h u, h v]
  let e : C(X, ℤ) ≃+ ℤ :=
    { toFun := fun f => f y
      invFun := fun n => .const X n
      left_inv := fun f => ContinuousMap.ext fun x =>
        PreconnectedSpace.constant inferInstance f.continuous
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨1, 0, by rw [e.toIntLinearEquiv.rank_eq, Module.rank_self, Nat.cast_one],
    by simp, rfl⟩

/-- A connected space whose first homology is free of rank `n` has characteristic at least
`1 - n`. -/
theorem exists_hasCircleEuler_of_firstHomology [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ} (e : AbelianizedFundamentalGroup X x₀ ≃+
      (Fin n → ℤ)) :
    ∃ χ : ℤ, 1 - (n : ℤ) ≤ χ ∧ HasCircleEuler X χ := by
  have hle : Module.rank ℤ (CircleClasses X) ≤ n := rank_le fun s hs => by
    choose g hg using fun u : s => circleClass_surjective (X := X) u
    simpa using card_le_of_products e g fun c hc => funext fun i =>
      Fintype.linearIndependent_iff.1 hs c (by
        have h := (circleClass_eq_zero_iff _).2 hc
        rw [← h]
        simp only [← hg]
        exact (map_sum (QuotientAddGroup.mk' (expMap X).range)
          (fun i => c i • Additive.ofMul (g i)) Finset.univ).symm.trans (by rfl)) i
  let e₀ : C(X, ℤ) ≃+ ℤ :=
    { toFun := fun f => f x₀
      invFun := fun n => .const X n
      left_inv := fun f => ContinuousMap.ext fun x =>
        PreconnectedSpace.constant inferInstance f.continuous
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨h₁, h⟩ := Cardinal.lt_aleph0.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)
  have : h₁ ≤ n := by exact_mod_cast h ▸ hle
  exact ⟨1 - h₁, by omega, 1, h₁, by
    rw [e₀.toIntLinearEquiv.rank_eq, Module.rank_self, Nat.cast_one],
    h, rfl⟩

/-! ### Subsets of a metric space -/

variable {M : Type} [MetricSpace M] {s t : Set M}

/-- A piece of a union of subsets as a subset of the union. -/
def pieceHomeomorph {s u : Set M} (h : s ⊆ u) : (Subtype.val ⁻¹' s : Set u) ≃ₜ s where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sequence of two closed subsets in numbers. -/
lemma exists_of_union (hs : IsClosed s) (ht : IsClosed t) {c : ℤ}
    (hc : HasCircleEuler (s ∩ t : Set M) c)
    (h : (∃ u, HasCircleEuler (s ∪ t : Set M) u) ∨
      ((∃ a, HasCircleEuler s a) ∧ ∃ b, HasCircleEuler t b)) :
    ∃ a b u : ℤ, HasCircleEuler s a ∧ HasCircleEuler t b ∧ HasCircleEuler (s ∪ t : Set M) u ∧
      u ≤ a + b - c ∧ ((s ∩ t).Finite → u = a + b - c) := by
  let A : Set (s ∪ t : Set M) := Subtype.val ⁻¹' s
  let B : Set (s ∪ t : Set M) := Subtype.val ⁻¹' t
  have eA := pieceHomeomorph (subset_union_left : s ⊆ s ∪ t)
  have eB := pieceHomeomorph (subset_union_right : t ⊆ s ∪ t)
  have eC : (A ∩ B : Set (s ∪ t : Set M)) ≃ₜ (s ∩ t : Set M) :=
    pieceHomeomorph (inter_subset_left.trans subset_union_left)
  obtain ⟨a, b, u, d, ha, hb, hu, he, hd, -⟩ := exists_nat_ranks_of_cover
    (hs.preimage continuous_subtype_val : IsClosed A) (ht.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.2) (hc.of_homeomorph eC.symm)
    (h.imp_right fun ⟨⟨a, ha⟩, b, hb⟩ =>
      ⟨⟨a, ha.of_homeomorph eA.symm⟩, b, hb.of_homeomorph eB.symm⟩)
  refine ⟨a, b, u, ha.of_homeomorph eA, hb.of_homeomorph eB, hu, by omega, fun hfin => ?_⟩
  have : Finite (s ∩ t : Set M) := hfin
  have : Finite (A ∩ B : Set (s ∪ t : Set M)) := Finite.of_equiv _ eC.symm.toEquiv
  have := hd hasCircleEuler_of_finite.2
  omega

/-- Additivity for two closed subsets that meet in finitely many points. -/
theorem HasCircleEuler.union (hs : IsClosed s) (ht : IsClosed t) {a b : ℤ}
    (ha : HasCircleEuler s a) (hb : HasCircleEuler t b) (hfin : (s ∩ t).Finite) :
    HasCircleEuler (s ∪ t : Set M) (a + b - (s ∩ t).ncard) := by
  have : Finite (s ∩ t : Set M) := hfin
  have hc := (hasCircleEuler_of_finite (X := (s ∩ t : Set M))).1
  rw [Nat.card_coe_set_eq] at hc
  obtain ⟨a', b', u, ha', hb', hu, -, he⟩ := exists_of_union hs ht hc (.inr ⟨⟨a, ha⟩, b, hb⟩)
  obtain rfl := ha.eq ha'
  obtain rfl := hb.eq hb'
  exact he hfin ▸ hu

/-- Additivity over finitely many disjoint closed subsets. -/
theorem HasCircleEuler.iUnion {ι : Type*} (S : Finset ι) (P : ι → Set M)
    (hP : ∀ i ∈ S, IsClosed (P i)) (hd : (S : Set ι).PairwiseDisjoint P) (χ : ι → ℤ)
    (h : ∀ i ∈ S, HasCircleEuler (P i) (χ i)) :
    HasCircleEuler (⋃ i ∈ S, P i : Set M) (∑ i ∈ S, χ i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have : IsEmpty (⋃ i ∈ (∅ : Finset ι), P i : Set M) := by simp
    simpa using hasCircleEuler_of_isEmpty (X := (⋃ i ∈ (∅ : Finset ι), P i : Set M))
  | insert j T hj ih =>
    have hdisj : P j ∩ (⋃ i ∈ T, P i) = ∅ := by
      refine disjoint_iff_inter_eq_empty.1 (disjoint_iUnion₂_right.2 fun i hi => ?_)
      exact hd (Finset.mem_insert_self j T) (Finset.mem_insert_of_mem hi)
        fun e => hj (e ▸ hi)
    have := HasCircleEuler.union (hP j (Finset.mem_insert_self j T))
      (isClosed_biUnion_finset fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (h j (Finset.mem_insert_self j T))
      (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        (hd.subset (Finset.coe_subset.2 (Finset.subset_insert j T)))
        fun i hi => h i (Finset.mem_insert_of_mem hi))
      (hdisj ▸ finite_empty)
    rw [hdisj, ncard_empty, Nat.cast_zero, sub_zero] at this
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact this

/-- The circle has characteristic zero. -/
theorem hasCircleEuler_circle : HasCircleEuler Circle 0 := by
  let arc : ℝ → Set Circle := fun a => Circle.exp '' Icc a (a + π)
  have harc : ∀ a, IsClosed (arc a) ∧ HasCircleEuler (arc a) 1 := fun a => by
    refine ⟨(isCompact_Icc.image Circle.exp.continuous).isClosed, ?_⟩
    have hinj : InjOn Circle.exp (Icc a (a + π)) := fun x hx y hy he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have hm0 : m = 0 := by
        have h1 : |(m : ℝ) * (2 * π)| < 1 * (2 * π) := abs_lt.2
          ⟨by linarith [hx.1, hy.2, Real.pi_pos], by linarith [hx.2, hy.1, Real.pi_pos]⟩
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
        have h2 := lt_of_mul_lt_mul_right h1 (by positivity)
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      simpa [hm0] using hm
    have : CompactSpace (Icc a (a + π)) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : ContractibleSpace (Icc a (a + π)) :=
      (convex_Icc a (a + π)).contractibleSpace (nonempty_Icc.2 (by linarith [Real.pi_pos]))
    exact hasCircleEuler_of_contractibleSpace.of_homeomorph (Continuous.homeoOfEquivCompactToT2
      (f := (Equiv.Set.imageOfInjOn _ _ hinj)) (by
        exact (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _))
  have hcov : arc 0 ∪ arc π = univ := eq_univ_of_forall fun z => by
    obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ Ico (0 : ℝ) (2 * π) ∧ Circle.exp x = z := by
      refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z), toIcoMod_mem_Ico' _ _, ?_⟩
      rw [toIcoMod, zsmul_eq_mul, Circle.exp_sub, Circle.exp_arg, Circle.exp_eq_one.2 ⟨_, rfl⟩,
        div_one]
    rcases le_total x π with hπ | hπ
    · exact .inl ⟨x, ⟨hx.1, by linarith⟩, rfl⟩
    · exact .inr ⟨x, ⟨hπ, by linarith [hx.2]⟩, rfl⟩
  have hint : arc 0 ∩ arc π = {Circle.exp 0, Circle.exp π} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨⟨x, hx, rfl⟩, y, hy, he⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have h1 : (-1 : ℝ) < m ∧ (m : ℝ) < 2 :=
        ⟨by nlinarith [hx.2, hy.1, Real.pi_pos], by nlinarith [hx.1, hy.2, Real.pi_pos]⟩
      have h2 : (-1 : ℤ) < m ∧ m < 2 := by exact_mod_cast h1
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · exact .inr (congrArg _ (by push_cast at hm; linarith [hx.2, hy.1]))
      · exact .inl (congrArg _ (by push_cast at hm; linarith [hx.1, hy.2]))
    · rintro z (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩, ⟨2 * π,
          ⟨by linarith [Real.pi_pos], by linarith⟩, by simp⟩⟩
      · exact ⟨⟨π, ⟨by linarith [Real.pi_pos], by linarith⟩, rfl⟩,
          ⟨π, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩⟩
  have h := HasCircleEuler.union (harc 0).1 (harc π).1 (harc 0).2 (harc π).2
    (hint ▸ toFinite _)
  rw [hint, ncard_pair fun h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h2 : (1 : ℤ) + 2 * m = 0 := by
      have : ((1 + 2 * m : ℤ) : ℝ) * π = 0 := by push_cast; linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right Real.pi_ne_zero
    omega] at h
  simpa using h.of_homeomorph ((Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle))

end Canon.CircleMaps
