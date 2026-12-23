import Canon.Published2.SphereGluing
import Canon.Lemmas.Links2.Manifold.CircleHalves
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.ConnectedSum.Sanity

/-!
# Tests for gluing along spheres

* One pair of balls in two manifolds: gluing gives exactly the connected sums
  (`isConnectedSum_iff`).
* Examples: every nonempty closed oriented manifold of positive dimension is glued from itself and
  a sphere (`exists_isGluedBy_sphere`), and a circle glued to itself along its two halves becomes
  two circles (`isGluedBy_halves`).
* Gluing along `n` pairs removes `2 n` balls (`ncard_centres`).
* Without balls the result is the disjoint union of the family (`isGluedBy_iff_of_isEmpty`), so two
  circles without balls do not give a circle (`not_isGluedBy_circle`).
-/

namespace SphereGluingSanity

open scoped Manifold ContDiff
open BordismB Published2 Published2.CircleHalves Metric Module

noncomputable section

/-- Gluing along `n` pairs removes `2 n` balls: their centres are `2 n` points. -/
theorem ncard_centres {m : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    {M : ι → ClosedOrientedManifold m} (D : SphereGluing M κ) :
    (Set.range fun p : κ × Bool => D.ball p.1 p.2 0).ncard = 2 * Nat.card κ := by
  have h : Function.Injective fun p : κ × Bool => D.ball p.1 p.2 0 := by
    intro p q hpq
    have := @D.injective_ball (p.1, p.2, 0) (q.1, q.2, 0) hpq
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 this.2.1
  rw [← Set.image_univ, Set.ncard_image_of_injective _ h, Set.ncard_univ, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

section Pair

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {a : EuclideanSpace ℝ (Fin m) → M.carrier}
  {b : EuclideanSpace ℝ (Fin m) → N.carrier}
  {ha : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ a} {ha' : Function.Injective a}
  {hb : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b} {hb' : Function.Injective b}
  {hM : (Manifold.Orientation.euclidean m).Preserves M.orientation a}
  {hN : (Manifold.Orientation.euclidean m).Reverses N.orientation b}

/-- A point of the first manifold is no centre of a ball exactly when it is not `a 0`. -/
theorem ne_centre_true (x : M.carrier) :
    (∀ (k : Unit) (s : Bool), (SphereGluing.pair M N a b ha ha' hb hb' hM hN).ball k s 0 ≠
      ⟨true, x⟩) ↔ x ≠ a 0 := by
  refine ⟨fun h hx => h () true (by rw [hx]; rfl), fun h k s hs => ?_⟩
  cases s
  · exact Bool.false_ne_true (congrArg Sigma.fst hs)
  · exact h (eq_of_heq (Sigma.mk.inj_iff.1 hs).2).symm

/-- A point of the second manifold is no centre of a ball exactly when it is not `b 0`. -/
theorem ne_centre_false (y : N.carrier) :
    (∀ (k : Unit) (s : Bool), (SphereGluing.pair M N a b ha ha' hb hb' hM hN).ball k s 0 ≠
      ⟨false, y⟩) ↔ y ≠ b 0 := by
  refine ⟨fun h hy => h () false (by rw [hy]; rfl), fun h k s hs => ?_⟩
  cases s
  · exact h (eq_of_heq (Sigma.mk.inj_iff.1 hs).2).symm
  · exact Bool.false_ne_true (congrArg Sigma.fst hs).symm

/-- A manifold glued from two along one pair of balls is their connected sum. -/
theorem isConnectedSum_of_isGluedBy {j : (Σ s : Bool, (cond s M N).carrier) → P.carrier}
    (h : (SphereGluing.pair M N a b ha ha' hb hb' hM hN).IsGluedBy P j) :
    Manifold3.IsConnectedSum M.orientation N.orientation P.orientation := by
  obtain ⟨h1, h2, h3⟩ := h
  have hinv {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
      EuclideanGeometry.inversion 0 1 u ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using hu
  have hglue (u : EuclideanSpace ℝ (Fin m)) (hu : u ≠ 0) :
      j ⟨true, a u⟩ = j ⟨false, b (EuclideanGeometry.inversion 0 1 u)⟩ :=
    (h3 _ _ ((ne_centre_true (a u)).2 (ha'.ne hu)) ((ne_centre_false _).2 (hb'.ne (hinv hu)))).2
      (Or.inr ⟨(), true, u, rfl, rfl⟩)
  have hinj {s : Bool} {x y : (cond s M N).carrier}
      (hx : ∀ (k : Unit) (t : Bool), (SphereGluing.pair M N a b ha ha' hb hb' hM hN).ball k t 0 ≠
        ⟨s, x⟩)
      (hy : ∀ (k : Unit) (t : Bool), (SphereGluing.pair M N a b ha ha' hb hb' hM hN).ball k t 0 ≠
        ⟨s, y⟩) (hxy : j ⟨s, x⟩ = j ⟨s, y⟩) : x = y := by
    rcases (h3 _ _ hx hy).1 hxy with h | ⟨k, t, u, hp, hq⟩
    · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
    · have h1 : s = t := by
        have := congrArg Sigma.fst hp
        cases t <;> exact this
      have h2 : s = !t := by
        have := congrArg Sigma.fst hq
        cases t <;> exact this
      cases t <;> simp_all
  refine Manifold3.isConnectedSum_of_mapsInto (j₁ := fun x => j ⟨true, x⟩)
    (j₂ := fun y => j ⟨false, y⟩) ha ha' hb hb' ⟨_, hM, hN⟩
    (fun x => (h1 true x.1 ((ne_centre_true _).2 x.2)).1)
    (fun x hx y hy => hinj (s := true) ((ne_centre_true x).2 hx) ((ne_centre_true y).2 hy))
    (fun y => (h1 false y.1 ((ne_centre_false _).2 y.2)).1)
    (fun x hx y hy => hinj (s := false) ((ne_centre_false x).2 hx) ((ne_centre_false y).2 hy))
    (fun x hx => (h1 true x ((ne_centre_true _).2 hx)).2)
    (fun y hy => (h1 false y ((ne_centre_false _).2 hy)).2) ?_ ?_ hglue
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨⟨s, x⟩, hx, rfl⟩ := h2 z
    cases s
    · exact Or.inr ⟨x, (ne_centre_false _).1 hx, rfl⟩
    · exact Or.inl ⟨x, (ne_centre_true _).1 hx, rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
      rcases (h3 _ _ ((ne_centre_true x).2 hx) ((ne_centre_false y).2 hy)).1 hxy.symm with
        h | ⟨k, t, u, hp, hq⟩
      · exact absurd (congrArg Sigma.fst h) (by simp)
      · cases t
        · exact absurd (congrArg Sigma.fst hp) (by simp [SphereGluing.pair])
        · have hxu : x = a u := eq_of_heq (Sigma.mk.inj_iff.1 hp).2
          exact ⟨x, ⟨u, fun hu => hx (hxu.trans (congrArg a hu)), hxu.symm⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨a u, ha'.ne hu, rfl⟩, _, hb'.ne (hinv hu), (hglue u hu).symm⟩

end Pair

/-- A connected sum of two closed oriented manifolds of positive dimension is glued from them along
one pair of balls. -/
theorem exists_isGluedBy_of_isConnectedSum {m : ℕ} [NeZero m] {M N P : ClosedOrientedManifold m}
    (h : Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) :
    ∃ (a : EuclideanSpace ℝ (Fin m) → M.carrier) (b : EuclideanSpace ℝ (Fin m) → N.carrier)
      (ha : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ a) (ha' : Function.Injective a)
      (hb : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b) (hb' : Function.Injective b)
      (hM : (Manifold.Orientation.euclidean m).Preserves M.orientation a)
      (hN : (Manifold.Orientation.euclidean m).Reverses N.orientation b)
      (j : (Σ s : Bool, (cond s M N).carrier) → P.carrier),
      (SphereGluing.pair M N a b ha ha' hb hb' hM hN).IsGluedBy P j := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨oE, hp, hr⟩, h6, h7, h8, h9, h10, h11, h12, h13,
    h14⟩ := Manifold3.isConnectedSum_iff_mapsInto.1 h
  have key : ∃ r : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      (Manifold.Orientation.euclidean m).Preserves M.orientation (i₁ ∘ r) ∧
        (Manifold.Orientation.euclidean m).Reverses N.orientation (i₂ ∘ r) := by
    rcases Manifold.Orientation.eq_euclidean_or_eq_neg
      (Manifold.Orientation.ofModel (𝓡 m) oE) with h | h
    · rw [← h]
      exact ⟨LinearIsometryEquiv.refl ℝ _, hp, hr⟩
    · have hv : EuclideanSpace.single (0 : Fin m) (1 : ℝ) ≠ 0 := by simp
      have hrev := Manifold.Orientation.euclidean_reverses_reflection _ hv
      rw [Manifold.Orientation.Reverses, ← h] at hrev
      have hd : MDifferentiable (𝓡 m) (𝓡 m)
          (Submodule.span ℝ {EuclideanSpace.single (0 : Fin m) (1 : ℝ)})ᗮ.reflection :=
        (Submodule.span ℝ {EuclideanSpace.single (0 : Fin m) (1 : ℝ)})ᗮ.reflection
          |>.toContinuousLinearEquiv.toDiffeomorph.mdifferentiable (by simp)
      exact ⟨_, hp.comp hrev (h1.contMDiff.mdifferentiable (by simp)) hd,
        Manifold.Orientation.Preserves.comp hr hrev (h3.contMDiff.mdifferentiable (by simp)) hd⟩
  obtain ⟨r, hM, hN⟩ := key
  have hrd : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ r :=
    r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hri (u : EuclideanSpace ℝ (Fin m)) :
      EuclideanGeometry.inversion 0 1 (r u) = r (EuclideanGeometry.inversion 0 1 u) := by
    simp [Manifold.inversion_zero_one]
  have hinv {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
      EuclideanGeometry.inversion 0 1 u ≠ 0 := by
    simpa [EuclideanGeometry.inversion_eq_center'] using hu
  have hd1 : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (i₁ ∘ r) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := hrd x) (hg := h1 (r x))
  have hd2 : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (i₂ ∘ r) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := hrd x) (hg := h3 (r x))
  have h01 : (i₁ ∘ r) 0 = i₁ 0 := by simp
  have h02 : (i₂ ∘ r) 0 = i₂ 0 := by simp
  refine ⟨i₁ ∘ r, i₂ ∘ r, hd1, h2.comp r.injective, hd2, h4.comp r.injective,
    hM, hN, fun p => match p with
      | ⟨true, x⟩ => j₁ x
      | ⟨false, y⟩ => j₂ y, ?_, ?_, ?_⟩
  · rintro (_ | _) x hx
    · rw [ne_centre_false, h02] at hx
      exact ⟨h8 ⟨x, hx⟩, h11 x hx⟩
    · rw [ne_centre_true, h01] at hx
      exact ⟨h6 ⟨x, hx⟩, h10 x hx⟩
  · intro z
    rcases h12.ge (Set.mem_univ z) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨⟨true, x⟩, (ne_centre_true x).2 (by rwa [h01]), rfl⟩
    · exact ⟨⟨false, x⟩, (ne_centre_false x).2 (by rwa [h02]), rfl⟩
  · have hglue (x : M.carrier) (y : N.carrier) (hx : x ≠ i₁ 0) (hy : y ≠ i₂ 0) :
        j₁ x = j₂ y ↔ ∃ u, x = i₁ (r u) ∧ y = i₂ (r (EuclideanGeometry.inversion 0 1 u)) := by
      constructor
      · intro hxy
        obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := h13.le ⟨⟨x, hx, rfl⟩, y, hy, hxy.symm⟩
        have hxu : x = i₁ u := h7 hx (h2.ne hu) hux.symm
        refine ⟨r.symm u, by simp [hxu], h9 hy (h4.ne ?_) ?_⟩
        · simpa using hinv (by simpa using hu)
        · rw [← hri, r.apply_symm_apply, ← h14 u hu, hux, hxy]
      · rintro ⟨u, rfl, rfl⟩
        rw [← hri]
        exact h14 _ fun hu => hx (congrArg i₁ hu)
    have hii {u : EuclideanSpace ℝ (Fin m)} :
        EuclideanGeometry.inversion 0 1 (EuclideanGeometry.inversion 0 1 u) = u :=
      EuclideanGeometry.inversion_inversion 0 one_ne_zero u
    rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ hp hq
    · rw [ne_centre_false, h02] at hp hq
      refine ⟨fun h => Or.inl (congrArg _ (h9 hp hq h)), ?_⟩
      rintro (h | ⟨k, _ | _, u, hu, hv⟩)
      · rw [h]
      · exact absurd (congrArg Sigma.fst hv) (by simp [SphereGluing.pair])
      · exact absurd (congrArg Sigma.fst hu) (by simp [SphereGluing.pair])
    · rw [ne_centre_false, h02] at hp
      rw [ne_centre_true, h01] at hq
      refine eq_comm.trans ((hglue y x hq hp).trans ⟨?_, ?_⟩)
      · rintro ⟨u, rfl, rfl⟩
        exact Or.inr ⟨(), false, EuclideanGeometry.inversion 0 1 u, rfl, by rw [hii]; rfl⟩
      · rintro (h | ⟨k, _ | _, u, hu, hv⟩)
        · exact absurd (congrArg Sigma.fst h) (by simp)
        · exact ⟨EuclideanGeometry.inversion 0 1 u, eq_of_heq (Sigma.mk.inj_iff.1 hv).2,
            by rw [hii]; exact eq_of_heq (Sigma.mk.inj_iff.1 hu).2⟩
        · exact absurd (congrArg Sigma.fst hu) (by simp [SphereGluing.pair])
    · rw [ne_centre_false, h02] at hq
      rw [ne_centre_true, h01] at hp
      refine (hglue x y hp hq).trans ⟨?_, ?_⟩
      · rintro ⟨u, rfl, rfl⟩
        exact Or.inr ⟨(), true, u, rfl, rfl⟩
      · rintro (h | ⟨k, _ | _, u, hu, hv⟩)
        · exact absurd (congrArg Sigma.fst h) (by simp)
        · exact absurd (congrArg Sigma.fst hu) (by simp [SphereGluing.pair])
        · exact ⟨u, eq_of_heq (Sigma.mk.inj_iff.1 hu).2, eq_of_heq (Sigma.mk.inj_iff.1 hv).2⟩
    · rw [ne_centre_true, h01] at hp hq
      refine ⟨fun h => Or.inl (congrArg _ (h7 hp hq h)), ?_⟩
      rintro (h | ⟨k, _ | _, u, hu, hv⟩)
      · rw [h]
      · exact absurd (congrArg Sigma.fst hu) (by simp [SphereGluing.pair])
      · exact absurd (congrArg Sigma.fst hv) (by simp [SphereGluing.pair])

/-- The manifolds glued from two closed oriented manifolds of positive dimension along one pair of
balls are their connected sums. -/
theorem isConnectedSum_iff {m : ℕ} [NeZero m] {M N P : ClosedOrientedManifold m} :
    Manifold3.IsConnectedSum M.orientation N.orientation P.orientation ↔
      ∃ (a : EuclideanSpace ℝ (Fin m) → M.carrier) (b : EuclideanSpace ℝ (Fin m) → N.carrier)
        (ha : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ a) (ha' : Function.Injective a)
        (hb : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ b) (hb' : Function.Injective b)
        (hM : (Manifold.Orientation.euclidean m).Preserves M.orientation a)
        (hN : (Manifold.Orientation.euclidean m).Reverses N.orientation b)
        (j : (Σ s : Bool, (cond s M N).carrier) → P.carrier),
        (SphereGluing.pair M N a b ha ha' hb hb' hM hN).IsGluedBy P j :=
  ⟨exists_isGluedBy_of_isConnectedSum, fun ⟨_, _, _, _, _, _, _, _, _, h⟩ =>
    isConnectedSum_of_isGluedBy h⟩

/-- The sphere of dimension `m` with its standard orientation. -/
def sphereManifold (m : ℕ) : ClosedOrientedManifold m where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  orientation := Manifold.sphereOrientation m

/-- Every nonempty closed oriented manifold of positive dimension is glued from itself and a sphere
along one pair of balls. -/
theorem exists_isGluedBy_sphere {m : ℕ} [NeZero m] (M : ClosedOrientedManifold m)
    [Nonempty M.carrier] :
    ∃ (D : SphereGluing (fun s : Bool => cond s M (sphereManifold m)) Unit)
      (j : (Σ s : Bool, (cond s M (sphereManifold m)).carrier) → M.carrier), D.IsGluedBy M j := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := isConnectedSum_iff.1
    (Manifold3.ConnectedSumTest.isConnectedSum_sphere_right M.orientation
      (sphereManifold m).orientation)
  exact ⟨_, _, h⟩

/-- Without balls the result of gluing is the disjoint union of the family. -/
theorem isGluedBy_iff_of_isEmpty {m : ℕ} {ι κ : Type*} [Finite ι] [Finite κ] [IsEmpty κ]
    {M : ι → ClosedOrientedManifold m} (D : SphereGluing M κ) {P : ClosedOrientedManifold m}
    {j : (Σ i, (M i).carrier) → P.carrier} :
    D.IsGluedBy P j ↔ Function.Bijective j ∧
      ∀ i, IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (fun x => j ⟨i, x⟩) ∧
        (M i).orientation.Preserves P.orientation fun x => j ⟨i, x⟩ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun p q h => ?_, fun y => ?_⟩, fun i =>
      ⟨fun x => (h1 i x isEmptyElim).1, fun x => (h1 i x isEmptyElim).2⟩⟩
    · exact ((h3 p q isEmptyElim isEmptyElim).1 h).resolve_right fun ⟨k, _⟩ => isEmptyElim k
    · obtain ⟨p, -, hp⟩ := h2 y
      exact ⟨p, hp⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i x _ => ⟨(h3 i).1 x, (h3 i).2 x⟩, fun y => ?_, fun p q _ _ =>
      ⟨fun h => Or.inl (h1 h), ?_⟩⟩
    · obtain ⟨p, hp⟩ := h2 y
      exact ⟨p, isEmptyElim, hp⟩
    · rintro (rfl | ⟨k, _⟩)
      · rfl
      · exact isEmptyElim k

/-! ### A circle glued to itself -/

/-- One pair of balls in the circle: its right half and, reversed, its left half. -/
def halves : SphereGluing (fun _ : Unit => circle) Unit where
  ball _ s u := match s with
    | true => ⟨(), rightBall u⟩
    | false => ⟨(), leftBall u⟩
  injective_ball := by
    rintro ⟨⟨⟩, s, u⟩ ⟨⟨⟩, t, v⟩ h
    have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    cases s <;> cases t
    · exact congrArg (fun w => ((), false, w)) (injective_leftBall h')
    · exact absurd h'.symm (rightBall_ne_leftBall v u)
    · exact absurd h' (rightBall_ne_leftBall u v)
    · exact congrArg (fun w => ((), true, w)) (injective_rightBall h')
  preserves_ball _ := ⟨(), rightBall, rfl, isLocalDiffeomorph_rightBall, preserves_rightBall⟩
  reverses_ball _ := ⟨(), leftBall, rfl, isLocalDiffeomorph_leftBall, reverses_leftBall⟩

/-- A point of the circle is the centre of neither half exactly when it is not real. -/
theorem ne_centre_halves (z : Circle) :
    (∀ k s, halves.ball k s 0 ≠ ⟨(), z⟩) ↔ (z : ℂ).im ≠ 0 := by
  constructor
  · intro h hz
    have h1 : (z : ℂ).re ≠ 0 := by
      intro h0
      exact Circle.coe_ne_zero z (Complex.ext h0 hz)
    rcases h1.lt_or_gt with h2 | h2
    · refine h () false (Sigma.ext rfl (heq_of_eq ?_))
      rw [eq_leftBall h2, hz]
      simp
      rfl
    · refine h () true (Sigma.ext rfl (heq_of_eq ?_))
      rw [eq_rightBall h2, hz]
      simp
      rfl
  · rintro h k s hs
    refine h ?_
    cases s
    · rw [← show leftBall 0 = z from eq_of_heq (Sigma.mk.inj_iff.1 hs).2]
      simp [im_leftBall]
    · rw [← show rightBall 0 = z from eq_of_heq (Sigma.mk.inj_iff.1 hs).2]
      simp [im_rightBall]

theorem isGluedBy_halves : halves.IsGluedBy (circle.sum circle) fun p => wrap p.2 := by
  have hpow (z : Circle) : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w ^ 4) z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine Manifold.isLocalDiffeomorphAt_of_comp_right
      (Manifold.isLocalDiffeomorph_circleExp (n := ∞) t) ?_
    have he : ((fun w : Circle => w ^ 4) ∘ Circle.exp) = fun s : ℝ => Circle.exp ((4 : ℝ) * s) :=
      funext fun s => (Circle.exp_natCast_mul s 4).symm
    rw [he]
    exact Manifold.isLocalDiffeomorph_circleExp_mul four_ne_zero t
  have hpres : Surface.circleOrientation.Preserves Surface.circleOrientation
      (fun w : Circle => w ^ 4) := by
    exact_mod_cast Surface.preserves_circleOrientation_zpow (n := 4) (by norm_num)
  have hcont : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟩ (z : Circle) hz
    rcases ((ne_centre_halves z).1 hz).lt_or_gt with h | h
    · have he : (Sum.inr ∘ fun w : Circle => w ^ 4) =ᶠ[nhds z] wrap := by
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h] with w hw
        exact (if_neg (not_lt.2 (le_of_lt hw))).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (isLocalDiffeomorphAt_inr_comp_iff.2 (hpow z)) he,
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2
          (hpres z)).congr_of_eventuallyEq he⟩
    · have he : (Sum.inl ∘ fun w : Circle => w ^ 4) =ᶠ[nhds z] wrap := by
        filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h] with w hw
        exact (if_pos hw).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (isLocalDiffeomorphAt_inl_comp_iff.2 (hpow z)) he,
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
          (hpres z)).congr_of_eventuallyEq he⟩
  · have hroot (w : Circle) (n : ℤ) :
        Circle.exp (((w : ℂ).arg + n * (2 * Real.pi)) / 4) ^ 4 = w := by
      rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (four_ne_zero' ℝ)]
      exact (Circle.exp_eq_exp.2 ⟨n, rfl⟩).trans (Circle.exp_arg w)
    rintro (w | w)
    · have h1 := Complex.neg_pi_lt_arg (show Circle from w)
      have h2 := Complex.arg_le_pi (show Circle from w)
      have h3 : 0 < (Circle.exp (((show Circle from w : ℂ).arg + (1 : ℤ) * (2 * Real.pi)) / 4) :
          ℂ).im := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> push_cast <;> linarith [Real.pi_pos]
      refine ⟨⟨(), _⟩, (ne_centre_halves _).2 h3.ne', (if_pos h3).trans ?_⟩
      exact congrArg Sum.inl (hroot w 1)
    · have h1 := Complex.neg_pi_lt_arg (show Circle from w)
      have h2 := Complex.arg_le_pi (show Circle from w)
      have h3 : (Circle.exp (((show Circle from w : ℂ).arg + (-1 : ℤ) * (2 * Real.pi)) / 4) :
          ℂ).im < 0 := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> push_cast <;> linarith [Real.pi_pos]
      refine ⟨⟨(), _⟩, (ne_centre_halves _).2 h3.ne, (if_neg h3.not_gt).trans ?_⟩
      exact congrArg Sum.inr (hroot w (-1))
  · rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, w⟩ hz hw
    have key := same_half_pow_iff ((ne_centre_halves z).1 hz) ((ne_centre_halves w).1 hw)
    refine (wrap_eq_wrap_iff z w).trans (key.trans ⟨?_, ?_⟩)
    · rintro (h | ⟨u, h, h'⟩ | ⟨u, h, h'⟩)
      · exact Or.inl (congrArg (Sigma.mk ()) h)
      · exact Or.inr ⟨(), true, u, congrArg (Sigma.mk ()) h, congrArg (Sigma.mk ()) h'⟩
      · exact Or.inr ⟨(), false, u, congrArg (Sigma.mk ()) h, congrArg (Sigma.mk ()) h'⟩
    · rintro (h | ⟨⟨⟩, _ | _, u, h, h'⟩)
      · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      · exact Or.inr (Or.inr ⟨u, eq_of_heq (Sigma.mk.inj_iff.1 h).2,
          eq_of_heq (Sigma.mk.inj_iff.1 h').2⟩)
      · exact Or.inr (Or.inl ⟨u, eq_of_heq (Sigma.mk.inj_iff.1 h).2,
          eq_of_heq (Sigma.mk.inj_iff.1 h').2⟩)

/-- Two circles without balls do not give a circle. -/
theorem not_isGluedBy_circle {κ : Type*} [Finite κ] [IsEmpty κ]
    (D : SphereGluing (fun _ : Bool => circle) κ)
    (j : (Σ _ : Bool, circle.carrier) → circle.carrier) : ¬ D.IsGluedBy circle j := by
  rw [isGluedBy_iff_of_isEmpty]
  rintro ⟨⟨hi, hs⟩, h⟩
  have hopen (s : Bool) : IsOpen (Set.range fun x : circle.carrier => j ⟨s, x⟩) :=
    (h s).1.isOpen_range
  have hc : IsClopen (Set.range fun x : circle.carrier => j ⟨true, x⟩) := by
    refine ⟨⟨?_⟩, hopen true⟩
    convert hopen false using 1
    ext y
    obtain ⟨⟨s, x⟩, rfl⟩ := hs y
    cases s <;> simp [hi.eq_iff]
  have : PreconnectedSpace circle.carrier := inferInstanceAs (PreconnectedSpace Circle)
  have hc' := hc.eq_univ ⟨_, (1 : Circle), rfl⟩
  obtain ⟨x, hx⟩ := hc'.ge (Set.mem_univ (j ⟨false, (1 : Circle)⟩))
  exact absurd (congrArg Sigma.fst (hi hx)) (by simp)

end

end SphereGluingSanity
