import Canon.Topology.Equivariant.RepresentationSphere
import Canon.AlgebraicTopology.Spectrum.GammaSpace.Equivariant
import Canon.Lemmas.Topology.SignRepresentation
import Canon.Models.OnePointSmash
import Mathlib.Algebra.Module.PUnit
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for representation spheres and the suspension by a representation

The sphere `S^V`: it is compact and Hausdorff, the group acts on it by continuous maps and fixes
the base point `∞`, its fixed points are those of `V` and `∞`, and for a real inner product
space `V` of finite dimension it is homeomorphic to the unit sphere of `ℝ^(dim V + 1)`.  For the
sign representation `σ` of `{±1}` on `ℝ` the fixed points of `S^σ` are `0` and `∞`.

The smash product `X ∧ S^V`: the classes `[x, s]`, when two of them agree, the base point, the
diagonal action, and the property of a quotient space.

The suspension `Σ^V X`: its base point and its action, computed for the sign representation; the
suspension of a point is a point; and `Σ^W S^V` is `S^(V × W)`, compatibly with the actions.
-/

namespace RepresentationSphere

universe u w

open scoped OnePoint
open MulAction Topology CategoryTheory

variable {G : Type w} {V W X : Type u}

/-! ### The representation sphere -/

theorem smul_base [SMul G V] (g : G) : g • (base : RepresentationSphere V) = base :=
  rfl

theorem smul_of [SMul G V] (g : G) (v : V) : g • of v = of (g • v) :=
  rfl

theorem of_ne_base (v : V) : of v ≠ base :=
  OnePoint.coe_ne_infty v

theorem of_injective : Function.Injective (of : V → RepresentationSphere V) :=
  OnePoint.coe_injective

theorem eq_base_or_eq_of (s : RepresentationSphere V) : s = base ∨ ∃ v, s = of v := by
  induction s using OnePoint.rec with
  | infty => exact .inl rfl
  | coe v => exact .inr ⟨v, rfl⟩

/-- The points of `S^V` other than the base point are those of `V`. -/
theorem range_of : Set.range (of : V → RepresentationSphere V) = {base}ᶜ := by
  ext s
  rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩
  · simpa using fun v => of_ne_base v
  · simpa using of_ne_base v

/-- The base point is fixed by the group. -/
theorem base_mem_fixedPoints [Monoid G] [MulAction G V] :
    base ∈ fixedPoints G (RepresentationSphere V) :=
  fun _ => rfl

/-- The fixed points of `S^V` are the base point and the fixed points of `V`. -/
theorem fixedPoints_eq [Monoid G] [MulAction G V] :
    fixedPoints G (RepresentationSphere V) = insert base (of '' fixedPoints G V) := by
  ext s
  rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩
  · simpa using base_mem_fixedPoints
  · simp only [mem_fixedPoints, smul_of, Set.mem_insert_iff, of_ne_base, Set.mem_image,
      false_or]
    exact ⟨fun h => ⟨v, fun g => of_injective (h g), rfl⟩,
      fun ⟨w, hw, e⟩ g => by rw [← of_injective e, hw g]⟩

theorem isOpenEmbedding_of [TopologicalSpace V] :
    IsOpenEmbedding (of : V → RepresentationSphere V) :=
  OnePoint.isOpenEmbedding_coe

theorem compactSpace [TopologicalSpace V] : CompactSpace (RepresentationSphere V) :=
  inferInstanceAs (CompactSpace (OnePoint V))

theorem t2Space [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V] :
    T2Space (RepresentationSphere V) :=
  inferInstanceAs (T2Space (OnePoint V))

/-- The representation sphere of a real inner product space of finite dimension `n` is
homeomorphic to the unit sphere of `ℝ^(n+1)`. -/
theorem nonempty_homeomorph_sphere [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Nonempty (RepresentationSphere V ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V + 1))) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-- The pointed space `PointedTopCat.representationSphere V` of the library is the representation
sphere with its base point. -/
theorem representationSphere_eq [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    PointedTopCat.representationSphere V = PointedTopCat.of (RepresentationSphere V) base :=
  rfl

/-- The sphere of the zero representation has two points. -/
theorem card_of_unique [Unique V] : Nat.card (RepresentationSphere V) = 2 := by
  change Nat.card (Option V) = 2
  simp [Nat.card_eq_fintype_card]

/-! ### The sign representation of `{±1}` on `ℝ` -/

/-- The units `±1` of `ℤ` act on the real line by isometries. -/
theorem dist_units_smul (u : ℤˣ) (x y : ℝ) : dist (u • x) (u • y) = dist x y := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def, Real.dist_eq]

theorem neg_one_smul_of_one : (-1 : ℤˣ) • of (1 : ℝ) = of (-1 : ℝ) := by
  change of (((-1 : ℤˣ) : ℤ) • (1 : ℝ)) = of (-1)
  simp

theorem neg_one_smul_of_one_ne : (-1 : ℤˣ) • of (1 : ℝ) ≠ of (1 : ℝ) := by
  rw [neg_one_smul_of_one]
  exact fun h => by have := of_injective h; norm_num at this

/-- The fixed points of the sphere of the sign representation are `0` and `∞`. -/
theorem fixedPoints_sign : fixedPoints ℤˣ (RepresentationSphere ℝ) = {base, of 0} := by
  refine (fixedPoints_eq (G := ℤˣ) (V := ℝ)).trans ?_
  congr 1
  ext s
  simp only [Set.mem_image, mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hx (-1)
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    rw [show x = 0 by linarith]
  · rintro rfl
    exact ⟨0, fun u => by simp, rfl⟩

/-! ### The smash product `X ∧ S^V` -/

namespace Smash

section

variable [Group G] [MulAction G X] {x₀ : fixedPoints G X}

theorem mk_surjective :
    Function.Surjective fun p : X × RepresentationSphere V => mk (x₀ := x₀) p.1 p.2 :=
  Quotient.mk_surjective

/-- Two pairs give the same point of `X ∧ S^V` if and only if they are equal, or each of them
has first coordinate the base point of `X` or second coordinate `∞`. -/
theorem mk_eq_mk_iff {x x' : X} {s s' : RepresentationSphere V} :
    mk (x₀ := x₀) x s = mk x' s' ↔
      x = x' ∧ s = s' ∨ (x = x₀ ∨ s = .base) ∧ (x' = x₀ ∨ s' = .base) := by
  refine Quotient.eq.trans ?_
  change (x, s) = (x', s') ∨ _ ↔ _
  rw [Prod.mk_inj]

/-- The pairs with first coordinate the base point of `X` or second coordinate `∞` are the
representatives of the base point. -/
theorem mk_eq_base_iff {x : X} {s : RepresentationSphere V} :
    mk x s = base V x₀ ↔ x = x₀ ∨ s = .base := by
  rw [base, mk_eq_mk_iff]
  tauto

theorem mk_base_left (s : RepresentationSphere V) : mk (x₀ : X) s = base V x₀ :=
  mk_eq_base_iff.2 (.inl rfl)

theorem mk_base_right (x : X) : mk x .base = base V x₀ :=
  mk_eq_base_iff.2 (.inr rfl)

/-- A pair whose second coordinate lies in `V` represents the base point only if its first
coordinate is the base point of `X`. -/
theorem mk_of_eq_base_iff {x : X} {v : V} : mk x (of v) = base V x₀ ↔ x = x₀ := by
  rw [mk_eq_base_iff, or_iff_left (of_ne_base v)]

/-- Away from the base point the map `(x, v) ↦ [x, v]` is injective. -/
theorem mk_of_injective {x x' : X} {v v' : V} (hx : x ≠ x₀) (h : mk (x₀ := x₀) x (of v) =
    mk x' (of v')) : x = x' ∧ v = v' := by
  rcases mk_eq_mk_iff.1 h with ⟨rfl, e⟩ | ⟨h₁, -⟩
  · exact ⟨rfl, of_injective e⟩
  · exact absurd h₁ (by simp [hx, of_ne_base])

/-- The group acts diagonally. -/
theorem smul_mk [MulAction G V] (g : G) (x : X) (s : RepresentationSphere V) :
    g • mk (x₀ := x₀) x s = mk (g • x) (g • s) :=
  rfl

/-- The smash product of a point with a representation sphere is a point. -/
theorem subsingleton [Subsingleton X] : Subsingleton (Smash V x₀) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective a
  obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective b
  exact mk_eq_mk_iff.2 (.inr ⟨.inl (Subsingleton.elim _ _), .inl (Subsingleton.elim _ _)⟩)

variable [TopologicalSpace X] [TopologicalSpace V]

theorem continuous_mk :
    Continuous fun p : X × RepresentationSphere V => mk (x₀ := x₀) p.1 p.2 :=
  continuous_quotient_mk'

/-- `X ∧ S^V` carries the quotient topology of `X × S^V`. -/
theorem isQuotientMap_mk :
    IsQuotientMap fun p : X × RepresentationSphere V => mk (x₀ := x₀) p.1 p.2 :=
  isQuotientMap_quotient_mk'

/-- The property of the smash product: a continuous map on `X × S^V` which is constant on the
pairs `(x₀, s)` and `(x, ∞)` factors in exactly one way through `X ∧ S^V`, by a continuous
map. -/
theorem existsUnique_continuous_lift {Y : Type*} [TopologicalSpace Y]
    {f : X × RepresentationSphere V → Y} (hf : Continuous f) (y₀ : Y)
    (h₁ : ∀ s, f (x₀, s) = y₀) (h₂ : ∀ x, f (x, .base) = y₀) :
    ∃! F : Smash V x₀ → Y, Continuous F ∧ ∀ x s, F (mk x s) = f (x, s) := by
  have key : ∀ p : X × RepresentationSphere V, p.1 = x₀ ∨ p.2 = .base → f p = y₀ := by
    rintro ⟨x, s⟩ (rfl | rfl)
    exacts [h₁ s, h₂ x]
  refine ⟨Quotient.lift f ?_, ⟨hf.quotient_lift _, fun x s => rfl⟩, fun F hF => ?_⟩
  · rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · rw [key p hp, key q hq]
  · funext a
    obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective a
    exact hF.2 x s

end

end Smash

/-! ### The suspension `Σ^V X`, a based `G`-space -/

section Suspension

open Smash

variable [Group G] [MulAction G X] [MulAction G V] [TopologicalSpace X] [ContinuousConstSMul G X]
  [TopologicalSpace V] [ContinuousConstSMul G V] {x₀ : fixedPoints G X}

/-- The base point of the suspension is the class of the pairs `(x₀, s)` and `(x, ∞)`. -/
theorem suspension_pt_eq_mk_iff {x : X} {s : RepresentationSphere V} :
    (suspension V x₀).V.pt = mk x s ↔ x = x₀ ∨ s = .base :=
  eq_comm.trans mk_eq_base_iff

/-- The group acts on the suspension diagonally. -/
theorem suspension_ρ_apply (g : G) (x : X) (s : RepresentationSphere V) :
    ((suspension V x₀).ρ g).right.hom (mk x s) = mk (g • x) (g • s) :=
  rfl

/-- The action of the group on the suspension fixes the base point. -/
theorem suspension_ρ_apply_pt (g : G) :
    ((suspension V x₀).ρ g).right.hom (suspension V x₀).V.pt = (suspension V x₀).V.pt :=
  Smash.smul_base g

/-- The suspension of a point is a point: here for the sign representation of `{±1}` on `ℝ`. -/
theorem subsingleton_suspension_sign_punit :
    Subsingleton (suspension ℝ (⟨PUnit.unit, fun _ => rfl⟩ : fixedPoints ℤˣ PUnit)).V.right :=
  Smash.subsingleton

/-- In `Σ^σ ℝ`, for `ℝ` based at `0` and `σ` the sign representation, every pair `(0, s)`
represents the base point. -/
theorem suspension_sign_pt_eq_mk_zero (s : RepresentationSphere ℝ) :
    (suspension ℝ SignRepresentation.zero).V.pt = mk 0 s :=
  (mk_base_left s).symm

/-- In `Σ^σ ℝ` every pair `(x, ∞)` represents the base point. -/
theorem suspension_sign_pt_eq_mk_base (x : ℝ) :
    (suspension ℝ SignRepresentation.zero).V.pt = mk x (.base : RepresentationSphere ℝ) :=
  (mk_base_right x).symm

/-- In `Σ^σ ℝ` the pair `(1, 1)` does not represent the base point. -/
theorem suspension_sign_pt_ne_mk_one_one :
    (suspension ℝ SignRepresentation.zero).V.pt ≠ mk 1 (of (1 : ℝ)) :=
  fun h => one_ne_zero (mk_of_eq_base_iff.1 h.symm)

/-- The element `-1` acts on `Σ^σ ℝ` through both coordinates: it sends `[1, 1]` to
`[-1, -1]`. -/
theorem suspension_sign_ρ_neg_one :
    ((suspension ℝ SignRepresentation.zero).ρ (-1)).right.hom (mk 1 (of (1 : ℝ))) =
      mk (-1) (of (-1)) := by
  rw [suspension_ρ_apply, SignRepresentation.neg_one_smul_one]
  exact congrArg (mk (-1)) neg_one_smul_of_one

/-- The element `-1` does not send `[1, 1]` to `[-1, 1]`: it acts on the sphere coordinate. -/
theorem suspension_sign_ρ_neg_one_ne_left :
    ((suspension ℝ SignRepresentation.zero).ρ (-1)).right.hom (mk 1 (of (1 : ℝ))) ≠
      mk (-1) (of 1) := by
  rw [suspension_sign_ρ_neg_one]
  intro h
  have := (mk_of_injective (x₀ := SignRepresentation.zero) (by norm_num [SignRepresentation.zero])
    h).2
  norm_num at this

/-- The element `-1` does not send `[1, 1]` to `[1, -1]`: it acts on the coordinate in `ℝ`. -/
theorem suspension_sign_ρ_neg_one_ne_right :
    ((suspension ℝ SignRepresentation.zero).ρ (-1)).right.hom (mk 1 (of (1 : ℝ))) ≠
      mk 1 (of (-1)) := by
  rw [suspension_sign_ρ_neg_one]
  intro h
  have := (mk_of_injective (x₀ := SignRepresentation.zero) (by norm_num [SignRepresentation.zero])
    h).1
  norm_num at this

end Suspension

/-- The suspension of a representation sphere is the representation sphere of the product:
`Σ^W S^V = S^V ∧ S^W` is homeomorphic to `S^(V × W)`, by the map `[v, w] ↦ (v, w)`, which
preserves the base points and commutes with the action of the group. -/
theorem exists_homeomorph_suspension_prod [Group G] [MulAction G V] [MulAction G W]
    [TopologicalSpace V] [TopologicalSpace W] [ContinuousConstSMul G V] [ContinuousConstSMul G W]
    [LocallyCompactSpace V] [T2Space V] [LocallyCompactSpace W] [T2Space W]
    (x₀ : fixedPoints G (RepresentationSphere V)) (hx₀ : (x₀ : RepresentationSphere V) = base) :
    ∃ e : Smash W x₀ ≃ₜ RepresentationSphere (V × W),
      (∀ v w, e (Smash.mk (of v) (of w)) = of (v, w)) ∧ e (suspension W x₀).V.pt = base ∧
        ∀ (g : G) a, e (((suspension W x₀).ρ g).right.hom a) = g • e a := by
  let f : RepresentationSphere V × RepresentationSphere W → RepresentationSphere (V × W) :=
    OnePointSmash.smashExt id
  have hf : Continuous f :=
    OnePointSmash.continuous_smashExt continuous_id fun K _ hK =>
      ⟨Prod.fst '' K, Prod.snd '' K, (hK.image continuous_fst).isClosed, hK.image continuous_fst,
        (hK.image continuous_snd).isClosed, hK.image continuous_snd,
        fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩⟩
  have f_left : ∀ t, f (x₀, t) = .base := fun _ => by rw [hx₀]; rfl
  have f_right : ∀ s, f (s, .base) = .base := fun s => by
    rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩ <;> rfl
  have f_eq_base : ∀ s t, f (s, t) = .base → s = x₀ ∨ t = .base := fun s t h => by
    rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩
    · exact .inl hx₀.symm
    · rcases eq_base_or_eq_of t with rfl | ⟨w, rfl⟩
      · exact .inr rfl
      · exact absurd h (of_ne_base (v, w))
  obtain ⟨F, ⟨hFc, hF⟩, -⟩ :=
    Smash.existsUnique_continuous_lift (x₀ := x₀) hf .base f_left f_right
  have hinj : Function.Injective F := by
    intro a b hab
    obtain ⟨⟨s, t⟩, rfl⟩ := Smash.mk_surjective a
    obtain ⟨⟨s', t'⟩, rfl⟩ := Smash.mk_surjective b
    simp only [hF] at hab
    by_cases h : s = x₀ ∨ t = .base
    · refine Smash.mk_eq_mk_iff.2 (.inr ⟨h, f_eq_base s' t' ?_⟩)
      rw [← hab]
      rcases h with rfl | rfl
      exacts [f_left t, f_right s]
    · rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩
      · exact absurd (.inl hx₀.symm) h
      rcases eq_base_or_eq_of t with rfl | ⟨w, rfl⟩
      · exact absurd (.inr rfl) h
      rcases eq_base_or_eq_of s' with rfl | ⟨v', rfl⟩
      · exact absurd hab (of_ne_base (v, w))
      rcases eq_base_or_eq_of t' with rfl | ⟨w', rfl⟩
      · exact absurd hab (of_ne_base (v, w))
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (of_injective hab)
      rfl
  have hsurj : Function.Surjective F := fun y => by
    rcases eq_base_or_eq_of y with rfl | ⟨⟨v, w⟩, rfl⟩
    · exact ⟨Smash.mk x₀ .base, (hF _ _).trans (f_left _)⟩
    · exact ⟨Smash.mk (of v) (of w), hF _ _⟩
  have := compactSpace (V := V)
  have := compactSpace (V := W)
  have := t2Space (V := V × W)
  have : CompactSpace (Smash W x₀) :=
    inferInstanceAs (CompactSpace (Quotient (smashSetoid W (x₀ : RepresentationSphere V))))
  refine ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩),
    fun v w => hF _ _, (hF _ _).trans (f_left _), fun g a => ?_⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := Smash.mk_surjective a
  change F (Smash.mk (g • s) (g • t)) = g • F (Smash.mk s t)
  rw [hF, hF]
  rcases eq_base_or_eq_of s with rfl | ⟨v, rfl⟩
  · rfl
  · rcases eq_base_or_eq_of t with rfl | ⟨w, rfl⟩ <;> rfl

end RepresentationSphere
