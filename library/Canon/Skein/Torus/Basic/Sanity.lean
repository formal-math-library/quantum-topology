/-
Tests for annulus systems on a surface and the blackboard framing of `Canon.Skein.Torus.Basic`.
-/
import Canon.Lemmas.Skein.TrivialCurve
import Canon.Skein.Torus.Basic

/-!
# Tests for the blackboard framing

* Examples: the annulus `S¹ × [0, 1]` as one annulus in itself, whose diagram is the core circle
  `S¹ × {½}`, a simple closed curve that bounds no disk in the annulus, with its blackboard
  framing; on the torus, the curve of a coprime slope `(p, q)` with the blackboard framing that
  the module gives it, the `(1, 0)` and `(0, 1)` curves being the two factor circles and their
  links the bands around them; the empty diagram.
* Non-examples: the whole of a non-empty surface is the diagram of no annulus system and has no
  blackboard framing; a point carries no annulus; for `p` and `q` not coprime the `(p, q)` curve
  is not injective and the `(p, q)` link is empty.
* The domain of the source: the diagram of an annulus system on a Hausdorff surface is a simple
  diagram of the source (finitely many disjoint simple closed curves, none bounding a disk)
  exactly when no core bounds a disk; the core of `S¹ × [0, 1]` is one, and the circle
  `|z| = 3/2` of the plane, which bounds a disk, has a blackboard framing without being one.
* Properties: the annuli are pairwise disjoint and each is injective, so the core circles are
  pairwise disjoint simple closed curves, and the diagram of a blackboard framing on a Hausdorff
  surface is a finite family of such curves; a blackboard framing lies in the level `F × {0}`,
  over the annuli, with the thickness coordinate pointing upward, the face `u = 1` above that
  level and the face `u = 0` below it; it has one component for each curve of the diagram, and
  the diagram is read back from it as the projection of its cores; for coprime `p` and `q` the
  `(p, q)` curve is the circle `x ^ (-q) y ^ p = 1` of the torus and the ribbon of the `(p, q)`
  link is the band `x ^ (-q) y ^ p ∈ exp [-1/4, 1/4]` around it in the level `0`; the pairs
  `(p, q)` and `(-p, -q)` give the same curve and the same link, and two coprime pairs give the
  same curve only when they are equal or opposite.
-/

noncomputable section

open Set unitInterval

namespace AnnulusSystem

variable {F : Type*} [TopologicalSpace F]

/-- The annulus `S¹ × [0, 1]` as one annulus in itself. -/
def self : AnnulusSystem (Circle × I) where
  ι := Unit
  toFun _ := ContinuousMap.id _
  injective := fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext rfl h

/-- The annulus system without annuli. -/
def empty (F : Type*) [TopologicalSpace F] : AnnulusSystem F where
  ι := Empty
  toFun := Empty.elim
  injective p _ _ := p.1.elim

/-- The source's example: the diagram of the annulus `S¹ × [0, 1]`, taken as one annulus in
itself, is its core circle `S¹ × {½}`. -/
theorem diagram_self : self.diagram = {x : Circle × I | (x.2 : ℝ) = 1 / 2} := by
  ext x
  simp only [diagram, self, mem_iUnion, mem_range, mem_ofPred_eq, ContinuousMap.id_apply]
  constructor
  · rintro ⟨_, θ, rfl⟩
    rfl
  · intro h
    exact ⟨(), x.1, Prod.ext rfl (Subtype.ext h.symm)⟩

/-- The source's example is a simple diagram: the core circle of the annulus `S¹ × [0, 1]` is a
simple closed curve, and it bounds no disk in the annulus, since the projection of the annulus
to `S¹` is injective on it. -/
theorem isSimpleClosedCurve_and_not_isTrivialCurve_diagram_self :
    Surface.IsSimpleClosedCurve self.diagram ∧ ¬ Surface.BoundsDisk self.diagram := by
  rw [diagram_self]
  refine ⟨⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩),
    (Continuous.isClosedEmbedding (by fun_prop) fun θ θ' h => (Prod.mk.inj h).1).isEmbedding,
    ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨θ, rfl⟩
      rfl
    · intro h
      exact ⟨x.1, Prod.ext rfl (Subtype.ext h.symm)⟩
  · exact not_isTrivialCurve_of_injOn ⟨Prod.fst, continuous_fst⟩ fun x hx y hy h =>
      Prod.ext h (Subtype.ext (hx.trans hy.symm))

/-- The same value for every system of annuli that are the identity of `S¹ × [0, 1]`: its
diagram lies on the circle at the middle `s = ½` of the annulus, not on a boundary circle. -/
theorem diagram_subset_of_forall_toFun_eq :
    ∀ N : AnnulusSystem (Circle × I), (∀ k x, N.toFun k x = x) →
      N.diagram ⊆ {x : Circle × I | (x.2 : ℝ) = 1 / 2} := by
  intro N h x hx
  simp only [diagram, mem_iUnion, mem_range] at hx
  obtain ⟨k, θ, rfl⟩ := hx
  rw [h]
  rfl

/-- Two annuli: in the disjoint union of two copies of the annulus `S¹ × [0, 1]`, indexed by
`Bool`, the two copies form an annulus system. -/
def pair : AnnulusSystem (Bool × Circle × I) where
  ι := Bool
  toFun b := ⟨fun x => (b, x), by fun_prop⟩
  injective := fun ⟨_, _⟩ ⟨_, _⟩ h => h

/-- An annulus system may have several annuli: a diagram is a family of curves. -/
theorem exists_ne : ∃ N : AnnulusSystem (Bool × Circle × I), ∃ k l : N.ι, k ≠ l :=
  ⟨pair, true, false, Bool.true_eq_false_eq_False⟩

/-- The diagram of the two annuli consists of the two core circles. -/
theorem diagram_pair : pair.diagram = {x : Bool × Circle × I | (x.2.2 : ℝ) = 1 / 2} := by
  ext x
  simp only [diagram, pair, mem_iUnion, mem_range, mem_ofPred_eq, ContinuousMap.coe_mk]
  constructor
  · rintro ⟨_, θ, rfl⟩
    rfl
  · intro h
    exact ⟨x.1, x.2.1, Prod.ext rfl (Prod.ext rfl (Subtype.ext h.symm))⟩

/-- The diagram of the system without annuli is empty. -/
theorem diagram_empty (F : Type*) [TopologicalSpace F] : (empty F).diagram = ∅ := by
  simp [diagram, empty]

/-- Each annulus of a system is injective. -/
theorem injective_toFun (N : AnnulusSystem F) (k : N.ι) : Function.Injective (N.toFun k) :=
  fun x y h => (Prod.mk.inj (@N.injective (k, x) (k, y) h)).2

/-- Distinct annuli of a system are disjoint. -/
theorem disjoint_range_toFun (N : AnnulusSystem F) {k l : N.ι} (hkl : k ≠ l) :
    Disjoint (range (N.toFun k)) (range (N.toFun l)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hkl (Prod.mk.inj (@N.injective (l, y) (k, x) hy)).1.symm

/-- The curves of the diagram are simple and pairwise disjoint: the core circles of the annuli
are jointly injective. -/
theorem injective_core (N : AnnulusSystem F) (s : I) :
    Function.Injective fun p : N.ι × Circle => N.toFun p.1 (p.2, s) := by
  rintro ⟨k, θ⟩ ⟨l, θ'⟩ h
  have h1 := @N.injective (k, θ, s) (l, θ', s) h
  simp only [Prod.mk.injEq] at h1 ⊢
  exact ⟨h1.1, h1.2.1⟩

/-- A boundary circle of an annulus does not meet the diagram: the diagram consists of the
core circles only. -/
theorem toFun_zero_notMem_diagram (N : AnnulusSystem F) (k : N.ι) (θ : Circle) :
    N.toFun k (θ, 0) ∉ N.diagram := by
  simp only [diagram, mem_iUnion, mem_range, not_exists]
  intro l θ' h
  have h1 := (Prod.mk.inj (Prod.mk.inj (@N.injective (l, θ', _) (k, θ, 0) h)).2).2
  have h2 := congrArg (Subtype.val : I → ℝ) h1
  norm_num at h2

/-- On a non-empty surface the diagram of an annulus system is never the whole surface. -/
theorem diagram_ne_univ [Nonempty F] (N : AnnulusSystem F) : N.diagram ≠ univ := by
  intro h
  by_cases hι : Nonempty N.ι
  · obtain ⟨k⟩ := hι
    exact N.toFun_zero_notMem_diagram k 1 (h ▸ mem_univ _)
  · obtain ⟨x⟩ := ‹Nonempty F›
    have hx : x ∈ N.diagram := h ▸ mem_univ x
    simp only [diagram, mem_iUnion] at hx
    exact hι ⟨hx.choose⟩

/-- A non-example: a point carries no annulus. -/
theorem isEmpty_of_subsingleton [Subsingleton F] (N : AnnulusSystem F) : IsEmpty N.ι := by
  refine ⟨fun k => ?_⟩
  have h := N.injective_toFun k (Subsingleton.elim (N.toFun k (1, 0)) (N.toFun k (1, 1)))
  have h2 := congrArg (Subtype.val : I → ℝ) (Prod.mk.inj h).2
  norm_num at h2

/-- The blackboard framing of an annulus system lies over its annuli: the point of parameters
`(θ, s, u)` of the `k`-th component lies over the point `(θ, s)` of the `k`-th annulus, at the
height `u - ½`. -/
theorem blackboard_toFun (N : AnnulusSystem F) (k : N.ι) (x : Circle × I × I) :
    (N.blackboard.toFun k x).1 = N.toFun k (x.1, x.2.1) ∧
      ((N.blackboard.toFun k x).2 : ℝ) = (x.2.2 : ℝ) - 1 / 2 :=
  ⟨rfl, rfl⟩

end AnnulusSystem

section Blackboard

variable {F : Type*} [TopologicalSpace F]

/-- The source's example: the annulus `S¹ × [0, 1]`, as one annulus in itself, gives a blackboard
framing of its core circle `S¹ × {½}`. -/
theorem isBlackboardFraming_self :
    IsBlackboardFraming {x : Circle × I | (x.2 : ℝ) = 1 / 2} AnnulusSystem.self.blackboard :=
  ⟨AnnulusSystem.self, AnnulusSystem.diagram_self, rfl⟩

/-- The empty diagram has a blackboard framing, without components. -/
theorem isBlackboardFraming_empty (F : Type*) [TopologicalSpace F] :
    IsBlackboardFraming (∅ : Set F) (AnnulusSystem.empty F).blackboard :=
  ⟨AnnulusSystem.empty F, AnnulusSystem.diagram_empty F, rfl⟩

/-- A blackboard framing of the empty diagram has no components. -/
theorem isEmpty_of_isBlackboardFraming_empty :
    ∀ (F : Type) [TopologicalSpace F] (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      IsBlackboardFraming ∅ L → IsEmpty L.ι := by
  rintro F _ L ⟨N, hN, rfl⟩
  refine ⟨fun k => ?_⟩
  have h : N.toFun k (1, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ N.diagram :=
    mem_iUnion.2 ⟨k, 1, rfl⟩
  rw [hN] at h
  exact h

/-- A non-example: the whole of a non-empty surface has no blackboard framing. -/
theorem not_isBlackboardFraming_univ :
    ∀ (F : Type) [TopologicalSpace F] [Nonempty F] (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      ¬ IsBlackboardFraming univ L := by
  rintro F _ _ L ⟨N, hN, -⟩
  exact N.diagram_ne_univ hN

/-- **The annuli face upward.**  In a blackboard framing the thickness coordinate `u` of each
component is the height above the level `-½`: the point of parameters `(θ, s, u)` lies at the
height `u - ½` of `F × (-1, 1)`, so the side of the annuli on which `u` grows is the upper one. -/
theorem IsBlackboardFraming.height_eq :
    ∀ (F : Type) [TopologicalSpace F] (D : Set F) (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      IsBlackboardFraming D L → ∀ (k : L.ι) (x : Circle × I × I),
        ((L.toFun k x).2 : ℝ) = (x.2.2 : ℝ) - 1 / 2 := by
  rintro F _ D L ⟨N, -, rfl⟩ k x
  rfl

/-- **The preferred side of the annuli is the upper one.**  In a blackboard framing the face
`u = 0` of each component lies below the level `0` of the annuli and the face `u = 1` above it,
and the height grows with the thickness coordinate `u`. -/
theorem IsBlackboardFraming.height_zero_neg_and_height_one_pos :
    ∀ (F : Type) [TopologicalSpace F] (D : Set F) (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      IsBlackboardFraming D L → ∀ (k : L.ι) (θ : Circle) (s : I),
        ((L.toFun k (θ, s, 0)).2 : ℝ) < 0 ∧ 0 < ((L.toFun k (θ, s, 1)).2 : ℝ) ∧
          StrictMono fun u : I => ((L.toFun k (θ, s, u)).2 : ℝ) := by
  rintro F _ D L ⟨N, -, rfl⟩ k θ s
  refine ⟨?_, ?_, fun u u' h => ?_⟩
  · show ((0 : I) : ℝ) - 1 / 2 < 0
    norm_num
  · show (0 : ℝ) < ((1 : I) : ℝ) - 1 / 2
    norm_num
  · show (u : ℝ) - 1 / 2 < (u' : ℝ) - 1 / 2
    have h' : (u : ℝ) < u' := h
    linarith

/-- **The annuli lie in the level `F × {0}`.**  The ribbon of a blackboard framing, the band in
the middle of each component, lies at the height `0`. -/
theorem IsBlackboardFraming.ribbon_subset :
    ∀ (F : Type) [TopologicalSpace F] (D : Set F) (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      IsBlackboardFraming D L → L.ribbon ⊆ {x | (x.2 : ℝ) = 0} := by
  rintro F _ D L ⟨N, -, rfl⟩ x ⟨k, θ, s, rfl⟩
  show (1 / 2 : ℝ) - 1 / 2 = 0
  norm_num

/-- **The diagram is read back from its blackboard framing**: it is the projection to the
surface of the cores of the components. -/
theorem IsBlackboardFraming.image_fst_coreSet :
    ∀ (F : Type) [TopologicalSpace F] (D : Set F) (L : FramedLink (F × Ioo (-1 : ℝ) 1)),
      IsBlackboardFraming D L → Prod.fst '' L.coreSet = D := by
  rintro F _ D L ⟨N, rfl, rfl⟩
  ext x
  simp only [FramedLink.coreSet, mem_image, mem_ofPred_eq, AnnulusSystem.diagram, mem_iUnion,
    mem_range]
  constructor
  · rintro ⟨_, ⟨k, θ, rfl⟩, rfl⟩
    exact ⟨k, θ, rfl⟩
  · rintro ⟨k, θ, rfl⟩
    exact ⟨_, ⟨k, θ, rfl⟩, rfl⟩

/-- **The diagram is a finite family of pairwise disjoint simple closed curves**, one for each
component of the framing, as the diagrams of the source are: on a Hausdorff surface the cores of
the annuli are embedded circles, and distinct annuli are disjoint. -/
theorem IsBlackboardFraming.exists_pairwise_disjoint_isSimpleClosedCurve :
    ∀ (F : Type) [TopologicalSpace F] [T2Space F] (D : Set F)
      (L : FramedLink (F × Ioo (-1 : ℝ) 1)), IsBlackboardFraming D L →
        ∃ C : L.ι → Set F, (∀ k, Surface.IsSimpleClosedCurve (C k)) ∧
          Pairwise (Function.onFun Disjoint C) ∧ D = ⋃ k, C k := by
  rintro F _ _ D L ⟨N, rfl, rfl⟩
  refine ⟨fun k => range fun θ => N.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩),
    fun k => ⟨fun θ => N.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩),
      (Continuous.isClosedEmbedding (by fun_prop) fun θ θ' h => ?_).isEmbedding, rfl⟩,
    fun k l hkl => ?_, rfl⟩
  · exact (Prod.mk.inj (N.injective_core _ (a₁ := (k, θ)) (a₂ := (k, θ')) h)).2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
    exact hkl (Prod.mk.inj (N.injective_core _ (a₁ := (l, θ')) (a₂ := (k, θ)) h)).1.symm

/-- A framed link is a blackboard framing of at most one diagram. -/
theorem IsBlackboardFraming.diagram_unique {D D' : Set F} {L : FramedLink (F × Ioo (-1 : ℝ) 1)}
    (h : IsBlackboardFraming D L) (h' : IsBlackboardFraming D' L) : D = D' := by
  obtain ⟨N, rfl, rfl⟩ := h
  obtain ⟨N', rfl, h2⟩ := h'
  ext x
  have key : ∀ {L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)}, L₁ = L₂ →
      (x ∈ Prod.fst '' L₁.coreSet ↔ x ∈ Prod.fst '' L₂.coreSet) := by
    rintro L₁ _ rfl
    exact Iff.rfl
  have e : ∀ M : AnnulusSystem F, x ∈ Prod.fst '' M.blackboard.coreSet ↔ x ∈ M.diagram := by
    intro M
    simp only [FramedLink.coreSet, mem_image, mem_ofPred_eq, AnnulusSystem.diagram, mem_iUnion,
      mem_range]
    constructor
    · rintro ⟨_, ⟨k, θ, rfl⟩, rfl⟩
      exact ⟨k, θ, rfl⟩
    · rintro ⟨k, θ, rfl⟩
      exact ⟨_, ⟨k, θ, rfl⟩, rfl⟩
  rw [← e N, ← e N']
  exact (key h2).symm

/-- On the torus, for coprime `p` and `q`, the framed link that the module attaches to the slope
`(p, q)` is a blackboard framing of the curve `z ↦ (z ^ p, z ^ q)`. -/
theorem isBlackboardFraming_blackboard_torusAnnuli {p q : ℤ} (h : Int.gcd p q = 1) :
    IsBlackboardFraming (range (torusCurve p q)) ((torusAnnuli p q).blackboard) := by
  refine ⟨torusAnnuli p q, ?_, rfl⟩
  ext x
  simp only [AnnulusSystem.diagram, torusAnnuli, mem_iUnion, mem_range, torusCurve,
    ContinuousMap.coe_mk]
  constructor
  · rintro ⟨_, θ, rfl⟩
    refine ⟨θ, ?_⟩
    norm_num
  · rintro ⟨θ, rfl⟩
    refine ⟨⟨(), h⟩, θ, ?_⟩
    norm_num

end Blackboard

section TorusCurve

/-! ### The `(p, q)` curve on the torus and the link `L_{p,q}` -/

/-- In a commutative group, for `p a + q b = 1`, the maps `(z, w) ↦ (z ^ p w ^ (-b), z ^ q w ^ a)`
and `(x, y) ↦ (x ^ a y ^ b, x ^ (-q) y ^ p)` are inverse to each other. -/
theorem zpow_bezout_identities {G : Type*} [CommGroup G] {p q a b : ℤ} (h : p * a + q * b = 1)
    (z w : G) :
    (z ^ p * w ^ (-b)) ^ (-q) * (z ^ q * w ^ a) ^ p = w ∧
      (z ^ a * w ^ b) ^ p * (z ^ (-q) * w ^ p) ^ (-b) = z ∧
        (z ^ a * w ^ b) ^ q * (z ^ (-q) * w ^ p) ^ a = w := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show p * -q + q * p = 0 by ring,
      show -b * -q + a * p = 1 by linear_combination h, zpow_zero, zpow_one, one_mul]
  · simp only [mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * p + -q * -b = 1 by linear_combination h,
      show b * p + p * -b = 0 by ring, zpow_zero, zpow_one, mul_one]
  · simp only [mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * q + -q * a = 0 by ring,
      show b * q + p * a = 1 by linear_combination h, zpow_zero, zpow_one, one_mul]

/-- **Values.**  The `(1, 0)` curve is the first factor circle `z ↦ (z, 1)`, the `(0, 1)` curve
is the second factor circle `z ↦ (1, z)`, and the two meet in the single point `(1, 1)`. -/
theorem torusCurve_one_zero_and_zero_one :
    (∀ z : Circle, torusCurve 1 0 z = (z, 1)) ∧ (∀ z : Circle, torusCurve 0 1 z = (1, z)) ∧
      range (torusCurve 1 0) ∩ range (torusCurve 0 1) = {(1, 1)} := by
  have h₁ : ∀ z : Circle, torusCurve 1 0 z = (z, 1) := fun z => by simp [torusCurve]
  have h₂ : ∀ z : Circle, torusCurve 0 1 z = (1, z) := fun z => by simp [torusCurve]
  refine ⟨h₁, h₂, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    rw [h₁, h₂] at hw
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hw
    rw [h₁, ← e₁, ← e₂]
    rfl
  · rintro rfl
    exact ⟨⟨1, h₁ 1⟩, ⟨1, h₂ 1⟩⟩

/-- **The label `(p, q)`.**  Over the line, with `t ↦ exp t` the covering of the circle, the
`(p, q)` curve is `t ↦ (exp (p t), exp (q t))`: while `t` runs once around the circle, the first
coordinate runs `p` times around the first factor and the second `q` times around the second. -/
theorem torusCurve_exp (p q : ℤ) (t : ℝ) :
    torusCurve p q (Circle.exp t) = (Circle.exp (p * t), Circle.exp (q * t)) := by
  simp [torusCurve]

/-- **The `(p, q)` curve is a simple closed curve exactly when `p` and `q` are coprime.** -/
theorem injective_torusCurve_iff (p q : ℤ) :
    Function.Injective (torusCurve p q) ↔ Int.gcd p q = 1 := by
  constructor
  · intro hinj
    by_contra hd
    -- a point `ζ ≠ 1` of the circle with `ζ ^ p = 1` and `ζ ^ q = 1`
    obtain ⟨ζ, hζ, hp, hq⟩ : ∃ ζ : Circle, ζ ≠ 1 ∧ ζ ^ p = 1 ∧ ζ ^ q = 1 := by
      rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | hpos
      · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
        exact ⟨Circle.exp Real.pi, Circle.exp_pi_ne_one, zpow_zero _, zpow_zero _⟩
      · have hd2 : 2 ≤ Int.gcd p q := by omega
        have hdR : (2 : ℝ) ≤ (Int.gcd p q : ℝ) := by exact_mod_cast hd2
        have hd0 : (Int.gcd p q : ℝ) ≠ 0 := by positivity
        refine ⟨Circle.exp (2 * Real.pi / Int.gcd p q), fun h1 => ?_, ?_, ?_⟩
        · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
          have hpi := Real.pi_pos
          have hlt : (2 * Real.pi / Int.gcd p q : ℝ) < 2 * Real.pi :=
            div_lt_self (by positivity) (by linarith)
          have hgt : (0 : ℝ) < 2 * Real.pi / Int.gcd p q := by positivity
          rw [hn] at hlt hgt
          have h₁ : (0 : ℝ) < n := by
            by_contra hle
            have : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (by positivity)
            linarith
          have h₂ : (n : ℝ) < 1 := by
            by_contra hge
            have : 1 * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_right (not_lt.1 hge) (by positivity)
            linarith
          have h₁' : (0 : ℤ) < n := by exact_mod_cast h₁
          have h₂' : n < (1 : ℤ) := by exact_mod_cast h₂
          omega
        · obtain ⟨k, hk⟩ := Int.gcd_dvd_left p q
          rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
          refine ⟨k, ?_⟩
          have : (p : ℝ) = (Int.gcd p q : ℝ) * k := by exact_mod_cast hk
          rw [this]
          field_simp
        · obtain ⟨k, hk⟩ := Int.gcd_dvd_right p q
          rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
          refine ⟨k, ?_⟩
          have : (q : ℝ) = (Int.gcd p q : ℝ) * k := by exact_mod_cast hk
          rw [this]
          field_simp
    refine hζ (hinj ?_)
    simp [torusCurve, hp, hq]
  · intro h z w hzw
    have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hzw
    have e₁' : z ^ p = w ^ p := e₁
    have e₂' : z ^ q = w ^ q := e₂
    calc z = z ^ (p * Int.gcdA p q + q * Int.gcdB p q) := by rw [hb, zpow_one]
      _ = (z ^ p) ^ Int.gcdA p q * (z ^ q) ^ Int.gcdB p q := by
        rw [zpow_add, zpow_mul, zpow_mul]
      _ = (w ^ p) ^ Int.gcdA p q * (w ^ q) ^ Int.gcdB p q := by rw [e₁', e₂']
      _ = w ^ (p * Int.gcdA p q + q * Int.gcdB p q) := by rw [zpow_add, zpow_mul, zpow_mul]
      _ = w := by rw [hb, zpow_one]

/-- For coprime `p` and `q` the `(p, q)` curve is the subgroup `x ^ (-q) y ^ p = 1` of the
torus. -/
theorem range_torusCurve {p q : ℤ} (h : Int.gcd p q = 1) :
    range (torusCurve p q) = {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p = 1} := by
  have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change (z ^ p) ^ (-q) * (z ^ q) ^ p = 1
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, show p * -q + q * p = 0 by ring, zpow_zero]
  · intro hx
    have hx' : x.1 ^ (-q) * x.2 ^ p = 1 := hx
    obtain ⟨-, h₂, h₃⟩ := zpow_bezout_identities hb x.1 x.2
    rw [hx', one_zpow, mul_one] at h₂ h₃
    exact ⟨x.1 ^ Int.gcdA p q * x.2 ^ Int.gcdB p q, Prod.ext h₂ h₃⟩

/-- **The curves of `(p, q)` and of `(-p, -q)` are the same circle run in opposite
directions.** -/
theorem torusCurve_neg (p q : ℤ) :
    (∀ z : Circle, torusCurve (-p) (-q) z = torusCurve p q z⁻¹) ∧
      range (torusCurve (-p) (-q)) = range (torusCurve p q) := by
  have h : ∀ z : Circle, torusCurve (-p) (-q) z = torusCurve p q z⁻¹ := fun z => by
    simp [torusCurve]
  refine ⟨h, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, (h z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, by rw [h, inv_inv]⟩

/-- The sign of `q` relative to `p` matters: the curves of `(1, 1)` and of `(1, -1)` are
different circles. -/
theorem range_torusCurve_one_one_ne : range (torusCurve 1 1) ≠ range (torusCurve 1 (-1)) := by
  intro h
  have hmem : torusCurve 1 (-1) (Circle.exp (Real.pi / 2)) ∈ range (torusCurve 1 1) := by
    rw [h]
    exact mem_range_self _
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj hz
  have e₁' : z ^ (1 : ℤ) = Circle.exp (Real.pi / 2) ^ (1 : ℤ) := e₁
  have e₂' : z ^ (1 : ℤ) = Circle.exp (Real.pi / 2) ^ (-1 : ℤ) := e₂
  rw [zpow_one, zpow_one] at e₁'
  rw [e₁', zpow_one, zpow_neg, zpow_one, eq_inv_iff_mul_eq_one, ← Circle.exp_add, add_halves]
    at e₂'
  exact Circle.exp_pi_ne_one e₂'

/-- **The label is read back from the curve, up to the direction.**  For coprime pairs, the
curves of `(p', q')` and of `(p, q)` are the same circle exactly when `(p', q') = ± (p, q)`. -/
theorem range_torusCurve_eq_iff {p q p' q' : ℤ} (h : Int.gcd p q = 1)
    (h' : Int.gcd p' q' = 1) :
    range (torusCurve p' q') = range (torusCurve p q) ↔
      (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  constructor
  · intro hr
    -- `z ^ (p q' - q p') = 1` for every `z` of the circle
    have hz : ∀ z : Circle, z ^ (p * q' - q * p') = 1 := fun z => by
      have hmem : torusCurve p' q' z ∈ range (torusCurve p q) := hr ▸ mem_range_self z
      rw [range_torusCurve h] at hmem
      have e : (z ^ p') ^ (-q) * (z ^ q') ^ p = 1 := hmem
      rw [← zpow_mul, ← zpow_mul, ← zpow_add] at e
      rw [← e]
      congr 1
      ring
    have hn : p * q' - q * p' = 0 := by
      by_contra hne
      have hne' : ((p * q' - q * p' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
      have e := hz (Circle.exp (Real.pi / ((p * q' - q * p' : ℤ) : ℝ)))
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hne'] at e
      exact Circle.exp_pi_ne_one e
    have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
    have e₁ : p' = p * (p' * Int.gcdA p q + q' * Int.gcdB p q) := by
      linear_combination (-p') * hb - Int.gcdB p q * hn
    have e₂ : q' = q * (p' * Int.gcdA p q + q' * Int.gcdB p q) := by
      linear_combination (-q') * hb + Int.gcdA p q * hn
    obtain ⟨k, rfl, rfl⟩ : ∃ k : ℤ, p' = p * k ∧ q' = q * k := ⟨_, e₁, e₂⟩
    rw [Int.gcd_mul_right, h, one_mul] at h'
    rcases Int.natAbs_eq_natAbs_iff.1 (h'.trans Int.natAbs_one.symm) with rfl | rfl
    · exact Or.inl ⟨mul_one p, mul_one q⟩
    · exact Or.inr ⟨mul_neg_one p, mul_neg_one q⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (torusCurve_neg p q).2

/-- **The ribbon of `L_{p,q}`.**  For coprime `p` and `q` the ribbon of the `(p, q)` link is, in
the level `0` of the thickened torus, the band of the points `(x, y)` with
`x ^ (-q) y ^ p = exp t` for some `|t| ≤ 1/4`: a neighbourhood in the torus of the `(p, q)` curve
`x ^ (-q) y ^ p = 1`. -/
theorem mem_ribbon_blackboard_torusAnnuli_iff {p q : ℤ} (h : Int.gcd p q = 1)
    (x : (Circle × Circle) × Ioo (-1 : ℝ) 1) :
    x ∈ (torusAnnuli p q).blackboard.ribbon ↔
      (x.2 : ℝ) = 0 ∧
        ∃ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), x.1.1 ^ (-q) * x.1.2 ^ p = Circle.exp t := by
  have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    refine ⟨?_, (FramedLink.band s : ℝ) - 1 / 2, ⟨?_, ?_⟩, ?_⟩
    · change (1 / 2 : ℝ) - 1 / 2 = 0
      norm_num
    · change -(1 / 4 : ℝ) ≤ (1 + 2 * (s : ℝ)) / 4 - 1 / 2
      linarith [s.2.1]
    · change (1 + 2 * (s : ℝ)) / 4 - 1 / 2 ≤ 1 / 4
      linarith [s.2.2]
    · exact (zpow_bezout_identities hb θ (Circle.exp ((FramedLink.band s : ℝ) - 1 / 2))).1
  · rintro ⟨h0, t, ⟨ht₁, ht₂⟩, hx⟩
    obtain ⟨-, h₂, h₃⟩ := zpow_bezout_identities hb x.1.1 x.1.2
    rw [hx] at h₂ h₃
    have hs : (FramedLink.band ⟨(4 * t + 1) / 2, by linarith, by linarith⟩ : ℝ) - 1 / 2 = t := by
      change (1 + 2 * ((4 * t + 1) / 2)) / 4 - 1 / 2 = t
      ring
    refine ⟨⟨(), h⟩, x.1.1 ^ Int.gcdA p q * x.1.2 ^ Int.gcdB p q,
      ⟨(4 * t + 1) / 2, by linarith, by linarith⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · change (x.1.1 ^ Int.gcdA p q * x.1.2 ^ Int.gcdB p q) ^ p * Circle.exp
        ((FramedLink.band ⟨(4 * t + 1) / 2, by linarith, by linarith⟩ : ℝ) - 1 / 2) ^
          (-Int.gcdB p q) = x.1.1
      rw [hs, h₂]
    · change (x.1.1 ^ Int.gcdA p q * x.1.2 ^ Int.gcdB p q) ^ q * Circle.exp
        ((FramedLink.band ⟨(4 * t + 1) / 2, by linarith, by linarith⟩ : ℝ) - 1 / 2) ^
          Int.gcdA p q = x.1.2
      rw [hs, h₃]
    · change (1 / 2 : ℝ) - 1 / 2 = (x.2 : ℝ)
      rw [h0]
      norm_num

/-- **Values.**  In the level `0`, the `(1, 0)` link is the band `y ∈ exp [-1/4, 1/4]` around
the first factor circle `y = 1` and the `(0, 1)` link is the band `x ∈ exp [-1/4, 1/4]` around
the second factor circle `x = 1`; they are different. -/
theorem ribbon_blackboard_torusAnnuli_one_zero_and_zero_one :
    (torusAnnuli 1 0).blackboard.ribbon =
        {x | (x.2 : ℝ) = 0 ∧ x.1.2 ∈ Circle.exp '' Icc (-(1 / 4) : ℝ) (1 / 4)} ∧
      (torusAnnuli 0 1).blackboard.ribbon =
        {x | (x.2 : ℝ) = 0 ∧ x.1.1 ∈ Circle.exp '' Icc (-(1 / 4) : ℝ) (1 / 4)} ∧
      (torusAnnuli 1 0).blackboard.ribbon ≠ (torusAnnuli 0 1).blackboard.ribbon := by
  have h₁ : (torusAnnuli 1 0).blackboard.ribbon =
      {x | (x.2 : ℝ) = 0 ∧ x.1.2 ∈ Circle.exp '' Icc (-(1 / 4) : ℝ) (1 / 4)} := by
    ext x
    rw [mem_ribbon_blackboard_torusAnnuli_iff (by norm_num : Int.gcd 1 0 = 1)]
    simp only [neg_zero, zpow_zero, zpow_one, one_mul, mem_ofPred_eq, mem_image]
    exact and_congr_right fun _ => ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩,
      fun ⟨t, ht, e⟩ => ⟨t, ht, e.symm⟩⟩
  have h₂ : (torusAnnuli 0 1).blackboard.ribbon =
      {x | (x.2 : ℝ) = 0 ∧ x.1.1 ∈ Circle.exp '' Icc (-(1 / 4) : ℝ) (1 / 4)} := by
    ext x
    rw [mem_ribbon_blackboard_torusAnnuli_iff (by norm_num : Int.gcd 0 1 = 1)]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one, mem_ofPred_eq, mem_image]
    refine and_congr_right fun _ =>
      ⟨fun ⟨t, ht, e⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
        fun ⟨t, ht, e⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
    · rw [Circle.exp_neg, ← e, inv_inv]
    · rw [Circle.exp_neg, e]
  refine ⟨h₁, h₂, fun h => ?_⟩
  -- the point `(exp π, 1)` lies on the first factor circle and not in the band around the second
  have hmem : (((Circle.exp Real.pi, 1), ⟨0, by norm_num, by norm_num⟩) :
      (Circle × Circle) × Ioo (-1 : ℝ) 1) ∈ (torusAnnuli 1 0).blackboard.ribbon := by
    rw [h₁]
    exact ⟨rfl, 0, ⟨by norm_num, by norm_num⟩, Circle.exp_zero⟩
  rw [h, h₂] at hmem
  obtain ⟨-, t, ⟨ht₁, ht₂⟩, e⟩ := hmem
  have e' : Circle.exp t = Circle.exp Real.pi := e
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e'
  have hpi := Real.two_le_pi
  rcases le_or_gt n (-1) with hle | hgt
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast hle
    nlinarith
  · have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    nlinarith

/-- **Outside the coprime pairs the link is empty**: the `(p, q)` link has one component when
`p` and `q` are coprime, and no component and an empty ribbon otherwise. -/
theorem nonempty_ι_torusAnnuli_iff (p q : ℤ) :
    (Nonempty (torusAnnuli p q).blackboard.ι ↔ Int.gcd p q = 1) ∧
      Subsingleton (torusAnnuli p q).blackboard.ι ∧
      (Int.gcd p q ≠ 1 → (torusAnnuli p q).blackboard.ribbon = ∅) := by
  refine ⟨⟨fun ⟨k⟩ => k.2, fun h => ⟨⟨(), h⟩⟩⟩, ⟨fun a b => Subtype.ext rfl⟩, fun h => ?_⟩
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨k, -⟩
  exact h k.2

/-- **`L_{p,q} = L_{-p,-q}`**: the links of `(p, q)` and of `(-p, -q)` have the same ribbon, and
so the same class up to isotopy. -/
theorem blackboard_torusAnnuli_neg (p q : ℤ) :
    (torusAnnuli (-p) (-q)).blackboard.ribbon = (torusAnnuli p q).blackboard.ribbon ∧
      (Quot.mk _ ((torusAnnuli (-p) (-q)).blackboard) :
          FramedLinkClass ((Circle × Circle) × Ioo (-1 : ℝ) 1))
        = Quot.mk _ ((torusAnnuli p q).blackboard) := by
  have hr : (torusAnnuli (-p) (-q)).blackboard.ribbon = (torusAnnuli p q).blackboard.ribbon := by
    by_cases h : Int.gcd p q = 1
    · have h' : Int.gcd (-p) (-q) = 1 := by rw [Int.neg_gcd, Int.gcd_neg]; exact h
      ext x
      rw [mem_ribbon_blackboard_torusAnnuli_iff h, mem_ribbon_blackboard_torusAnnuli_iff h']
      have key : x.1.1 ^ (- -q) * x.1.2 ^ (-p) = (x.1.1 ^ (-q) * x.1.2 ^ p)⁻¹ := by
        rw [mul_inv, ← zpow_neg, ← zpow_neg]
      refine and_congr_right fun _ =>
        ⟨fun ⟨t, ht, e⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
          fun ⟨t, ht, e⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
      · rw [Circle.exp_neg, ← e, key, inv_inv]
      · rw [Circle.exp_neg, ← e, key]
    · have h' : Int.gcd (-p) (-q) ≠ 1 := by rw [Int.neg_gcd, Int.gcd_neg]; exact h
      rw [(nonempty_ι_torusAnnuli_iff p q).2.2 h,
        (nonempty_ι_torusAnnuli_iff (-p) (-q)).2.2 h']
  refine ⟨hr, Quot.sound ⟨ContinuousMap.id _, ?_, ?_⟩⟩
  · exact ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩
  · rw [ContinuousMap.coe_id, image_id, hr]

end TorusCurve

section SimpleDiagrams

/-! ### The simple diagrams of the source -/

variable {F : Type*} [TopologicalSpace F]

/-- The simple diagrams of the source: the unions of finitely many pairwise disjoint simple
closed curves of `F`, none of which bounds a disk in `F`. -/
def IsSimpleDiagramSet (D : Set F) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set F), (∀ k, Surface.IsSimpleClosedCurve (C k)) ∧
    (∀ k, ¬ Surface.BoundsDisk (C k)) ∧ Pairwise (Function.onFun Disjoint C) ∧ D = ⋃ k, C k

/-- A connected set that lies in the union of finitely many pairwise disjoint closed sets lies
in one of them. -/
theorem exists_subset_of_isPreconnected {ι : Type*} [Finite ι] {S : Set F}
    (hS : IsPreconnected S) (hne : S.Nonempty) {C : ι → Set F} (hC : ∀ k, IsClosed (C k))
    (hd : Pairwise (Function.onFun Disjoint C)) (hsub : S ⊆ ⋃ k, C k) : ∃ k, S ⊆ C k := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨j, ?_⟩
  have hv : IsClosed (⋃ i : {i // i ≠ j}, C i) := isClosed_iUnion_of_finite fun i => hC i
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS (C j) _ (hC j) hv
    (fun y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩))
    (by
      refine eq_empty_of_forall_notMem ?_
      rintro y ⟨-, hyj, hyv⟩
      obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 hyv
      exact Set.disjoint_left.1 (hd hij) hi hyj) with h | h
  · exact h
  · obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 (h hx)
    exact absurd hj (Set.disjoint_left.1 (hd hij) hi)

/-- **The source's notion given back.**  On a Hausdorff surface the diagram of a system of
annuli is a simple diagram of the source exactly when none of the core circles bounds a disk:
an annulus system all of whose cores are essential is a family of annuli around the curves of a
simple diagram, as in the source, and an annulus system with an inessential core has a diagram
that is not simple. -/
theorem AnnulusSystem.isSimpleDiagramSet_diagram_iff [T2Space F] (N : AnnulusSystem F) :
    IsSimpleDiagramSet N.diagram ↔
      ∀ k, ¬ Surface.BoundsDisk
        (range fun θ : Circle => N.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  set core : N.ι → Circle → F := fun k θ => N.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩)
    with hcore
  have hcont : ∀ k, Continuous (core k) := fun k => by
    rw [hcore]
    fun_prop
  have hinj : ∀ {k l : N.ι} {θ θ' : Circle}, core k θ = core l θ' → k = l ∧ θ = θ' :=
    fun {k l θ θ'} h => Prod.mk.inj (N.injective_core _ (a₁ := (k, θ)) (a₂ := (l, θ')) h)
  have hsimple : ∀ k, Surface.IsSimpleClosedCurve (range (core k)) := fun k =>
    ⟨core k,
      (Continuous.isClosedEmbedding (hcont k) fun θ θ' h => (hinj h).2).isEmbedding, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k => range (core k)) := fun k l hkl => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
    exact hkl (hinj h).1.symm
  have hD : N.diagram = ⋃ k, range (core k) := rfl
  constructor
  · rintro ⟨ι, hι, C, hC, hess, hCd, hCD⟩ k htriv
    have hclosedC : ∀ j, IsClosed (C j) := fun j => by
      obtain ⟨γ, he, hγ⟩ := hC j
      rw [← hγ]
      exact (isCompact_range he.continuous).isClosed
    have hconnC : ∀ j, IsPreconnected (C j) ∧ (C j).Nonempty := fun j => by
      obtain ⟨γ, he, hγ⟩ := hC j
      rw [← hγ]
      exact ⟨(isConnected_range he.continuous).isPreconnected, range_nonempty _⟩
    have hclosed : ∀ l, IsClosed (range (core l)) := fun l =>
      (isCompact_range (hcont l)).isClosed
    -- the core `k` lies in one curve `C j`, which lies in one core `l`, and `l = k`
    obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected
      (isConnected_range (hcont k)).isPreconnected (range_nonempty _) hclosedC hCd
      (by rw [← hCD, hD]; exact subset_iUnion (fun k => range (core k)) k)
    obtain ⟨l, hl⟩ := exists_subset_of_isPreconnected (hconnC j).1 (hconnC j).2 hclosed hdisj
      (by rw [← hD, hCD]; exact subset_iUnion C j)
    have hkl : k = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (mem_range_self 1) (hl (hj (mem_range_self 1)))
    subst hkl
    exact hess j (by rwa [← Subset.antisymm hj hl])
  · intro h
    exact ⟨N.ι, inferInstance, fun k => range (core k), hsimple, h, hdisj, hD⟩

/-- The same for a blackboard framing `L` of `D`, read on `L`: `D` is a simple diagram of the
source exactly when the projection to the surface of no core of `L` bounds a disk. -/
theorem IsBlackboardFraming.isSimpleDiagramSet_iff [T2Space F] {D : Set F}
    {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (h : IsBlackboardFraming D L) :
    IsSimpleDiagramSet D ↔ ∀ k, ¬ Surface.BoundsDisk (Prod.fst '' range (L.core k)) := by
  obtain ⟨N, rfl, rfl⟩ := h
  rw [N.isSimpleDiagramSet_diagram_iff]
  have e : ∀ k : N.ι, Prod.fst '' range (N.blackboard.core k) =
      range fun θ : Circle => N.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩) := fun k => by
    ext x
    constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
      exact ⟨θ, rfl⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨_, ⟨θ, rfl⟩, rfl⟩
  exact forall_congr' fun k => by rw [e k]

/-- The source's example is a simple diagram: the core of the annulus `S¹ × [0, 1]`. -/
theorem AnnulusSystem.isSimpleDiagramSet_diagram_self :
    IsSimpleDiagramSet AnnulusSystem.self.diagram :=
  ⟨Unit, inferInstance, fun _ => AnnulusSystem.self.diagram,
    fun _ => AnnulusSystem.isSimpleClosedCurve_and_not_isTrivialCurve_diagram_self.1,
    fun _ => AnnulusSystem.isSimpleClosedCurve_and_not_isTrivialCurve_diagram_self.2,
    fun _ _ h => absurd rfl h, (iUnion_const _).symm⟩

/-- The round annulus `1 ≤ |z| ≤ 2` of the plane, as a system of one annulus. -/
def AnnulusSystem.round : AnnulusSystem ℂ where
  ι := Unit
  toFun _ := ⟨fun x => ((1 + (x.2 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s⟩ ⟨⟨⟩, θ', s'⟩ h
    have h' : ((1 + (s : ℝ) : ℝ) : ℂ) * (θ : ℂ) = ((1 + (s' : ℝ) : ℝ) : ℂ) * (θ' : ℂ) := h
    have hs : (0 : ℝ) ≤ 1 + (s : ℝ) := by linarith [s.2.1]
    have hs' : (0 : ℝ) ≤ 1 + (s' : ℝ) := by linarith [s'.2.1]
    have hn := congrArg norm h'
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg hs'] at hn
    have hss : s = s' := Subtype.ext (by linarith)
    subst hss
    have hne : ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [s.2.1] : (1 + (s : ℝ)) ≠ 0)
    rw [Circle.ext (mul_left_cancel₀ hne h')]

/-- **Wider than the source.**  The circle `|z| = 3/2` of the plane is the diagram of the round
annulus and has a blackboard framing, although it bounds a disk and so is not a simple diagram
of the source: the relation does not ask that the curves be essential. -/
theorem AnnulusSystem.diagram_round :
    AnnulusSystem.round.diagram = {z : ℂ | ‖z‖ = 3 / 2} ∧
      IsBlackboardFraming {z : ℂ | ‖z‖ = 3 / 2} AnnulusSystem.round.blackboard ∧
        Surface.BoundsDisk {z : ℂ | ‖z‖ = 3 / 2} ∧ ¬ IsSimpleDiagramSet {z : ℂ | ‖z‖ = 3 / 2} := by
  have hval : ∀ (k : AnnulusSystem.round.ι) (θ : Circle),
      AnnulusSystem.round.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩) =
        (3 / 2 : ℂ) * (θ : ℂ) := fun k θ => by
    change ((1 + (1 / 2 : ℝ) : ℝ) : ℂ) * (θ : ℂ) = (3 / 2 : ℂ) * (θ : ℂ)
    push_cast
    norm_num
  have hrange : ∀ k : AnnulusSystem.round.ι, (range fun θ : Circle =>
      AnnulusSystem.round.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩)) =
        {z : ℂ | ‖z‖ = 3 / 2} := fun k => by
    ext z
    constructor
    · rintro ⟨θ, rfl⟩
      change ‖AnnulusSystem.round.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩)‖ = 3 / 2
      rw [hval, norm_mul, Circle.norm_coe]
      norm_num
    · intro hz
      have hz' : ‖z‖ = 3 / 2 := hz
      have h1 : ‖z / (3 / 2 : ℂ)‖ = 1 := by
        rw [norm_div, hz']
        norm_num
      refine ⟨⟨z / (3 / 2 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩, (hval k _).trans ?_⟩
      change (3 / 2 : ℂ) * (z / (3 / 2 : ℂ)) = z
      field_simp
  have hd : AnnulusSystem.round.diagram = {z : ℂ | ‖z‖ = 3 / 2} := by
    rw [← hrange ()]
    ext z
    simp only [AnnulusSystem.diagram, mem_iUnion, mem_range]
    exact ⟨fun ⟨_, θ, h⟩ => ⟨θ, h⟩, fun ⟨θ, h⟩ => ⟨(), θ, h⟩⟩
  have htriv : Surface.BoundsDisk {z : ℂ | ‖z‖ = 3 / 2} := by
    refine ⟨fun z => (3 / 2 : ℂ) * (z : ℂ), ?_, ?_⟩
    · exact ((Homeomorph.mulLeft₀ (3 / 2 : ℂ) (by norm_num)).isEmbedding).comp
        Topology.IsEmbedding.subtypeVal
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : ‖(z : ℂ)‖ = 1 := hz
        rw [mem_ofPred_eq, norm_mul, hz']
        norm_num
      · intro hw
        have hw' : ‖w‖ = 3 / 2 := hw
        have h1 : ‖w / (3 / 2 : ℂ)‖ = 1 := by
          rw [norm_div, hw']
          norm_num
        refine ⟨⟨w / (3 / 2 : ℂ), by rw [mem_closedBall_zero_iff, h1]⟩, h1, ?_⟩
        change (3 / 2 : ℂ) * (w / (3 / 2 : ℂ)) = w
        field_simp
  refine ⟨hd, ⟨AnnulusSystem.round, hd, rfl⟩, htriv, fun hs => ?_⟩
  rw [← hd, AnnulusSystem.isSimpleDiagramSet_diagram_iff] at hs
  exact hs () (by rw [hrange ()]; exact htriv)

end SimpleDiagrams

end
