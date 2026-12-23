import Canon.PlanarAlgebra.AnnularTL.Shaded
import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Turnbacks
import Canon.PlanarAlgebra.AnnularTL.Diagram.Sanity
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary

/-!
# Tests of shaded annular diagrams

Turnbacks joining the points `2i` and `2i + 1` with enough closed curves join any two objects;
the rotation by two points and the double loop are shaded, the rotation by one point, a single
loop that keeps the shading and a cap with the wrong number of curves are not.
-/

namespace AnnularTL.ShadedSanity

open Sum Witnesses

/-- The weights and numbers of marked points. -/
theorem size_values :
    (ShadedObj.empty true).size = 0 ∧ (ShadedObj.empty false).weight = 0 ∧
      (ShadedObj.marked 3).size = 6 ∧ (ShadedObj.marked 3).weight = 3 := by decide

/-- An object is determined by its weight, but for the two shadings of weight zero. -/
theorem weight_determines (x : ShadedObj) :
    (x.weight = 0 → x = .empty true ∨ x = .empty false) ∧
      ∀ k : ℕ+, x.weight = k → x = .marked k := by
  rcases x with (_ | _) | j
  · exact ⟨fun _ => .inr rfl, fun k h => absurd h k.pos.ne⟩
  · exact ⟨fun _ => .inl rfl, fun k h => absurd h k.pos.ne⟩
  · exact ⟨fun h => absurd h j.pos.ne', fun k h => congrArg ShadedObj.marked (PNat.eq h)⟩

/-- Without marked points there are the two empty boundaries only. -/
theorem eq_empty_of_weight_eq_zero : ∀ x : ShadedObj, x.weight = 0 → ∃ s, x = .empty s := by
  rintro (s | k) h
  exacts [⟨s, rfl⟩, absurd h k.pos.ne']

/-- The two boundaries without marked points are different objects. -/
theorem empty_ne : ShadedObj.empty true ≠ ShadedObj.empty false := by decide

/-- The interval in front of the point `0` is unshaded and the shading alternates; without
marked points it is the shading of the object. -/
theorem gapShade_values :
    (ShadedObj.marked 2).gapShade 0 = false ∧ (ShadedObj.marked 2).gapShade 1 = true ∧
      (ShadedObj.marked 2).gapShade (-1) = true ∧ (ShadedObj.marked 2).gapShade 4 = false ∧
      (ShadedObj.empty true).gapShade 1 = true ∧ (ShadedObj.empty false).gapShade 1 = false := by
  decide

/-- Rotation by one marked point exchanges the shadings, so it is not shaded. -/
theorem not_isShaded_rotation_one (k : ℕ+) :
    ¬ Diagram.IsShaded (.marked k) (.marked k) (Diagram.rotation _ 1) := by
  intro h
  have h' := h.1 (0, ⟨0, by simp [ShadedObj.size, ShadedObj.weight]⟩) _ rfl
  simp only [id_eq, Point.pos_shift] at h'
  simp [ShadedObj.gapShade, Point.pos] at h'

/-- One loop changes the shading and two keep it. -/
theorem not_isShaded_concentric :
    ¬ Diagram.IsShaded (.empty false) (.empty false) (Diagram.concentric 1) ∧
      ¬ Diagram.IsShaded (.empty false) (.empty true) (Diagram.concentric 2) ∧
      ¬ Diagram.IsShaded (.empty true) (.empty true) (Diagram.concentric 3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have h' := h.2 (fun a => (a.2 : Fin 0).elim0) 0 0 (fun a => (a.2 : Fin 0).elim0)
      (fun a => (a.2 : Fin 0).elim0)
    revert h'
    decide

/-- Turnbacks from `0⁻` to `[1]` with the arc over the shaded interval need a closed curve. -/
theorem not_isShaded_turnbacks :
    ¬ Diagram.IsShaded (.empty true) (.marked 1) (turnbacks 0 1 0) := by
  intro h
  have h' := h.2 (fun a => (a.2 : Fin 0).elim0) 0 0 (fun a => (a.2 : Fin 0).elim0) ?_
  · revert h'; decide
  · rintro ⟨q, i⟩ b hb ⟨h₁, h₂⟩
    obtain rfl : (q, flipPoint i) = b := Sum.inr.inj hb
    have e : ((ShadedObj.marked 1).size : ℤ) = 2 := rfl
    simp only [Point.pos, flipPoint_val, e] at h₁ h₂
    omega

/-- A turnback from `0⁻` to `[1]` over the shaded interval with one closed curve is shaded. -/
theorem exists_isShaded_outer_turnback :
    ∃ D : Diagram (ShadedObj.empty true).size (ShadedObj.marked 1).size,
      D.loops = 1 ∧ D.arc (inr (0, (0 : Fin 2))) = inr (0, (1 : Fin 2)) ∧
        D.IsShaded (.empty true) (.marked 1) := by
  refine ⟨turnbacks 0 1 1, rfl, rfl, fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => ?_⟩
  rw [gapShade_exposed (.marked 1) j fun u hu => hj u _ rfl hu]
  rfl

/-- A turnback from `[1]` to `0⁻` over the shaded interval with one closed curve is shaded. -/
theorem exists_isShaded_inner_turnback :
    ∃ D : Diagram (ShadedObj.marked 1).size (ShadedObj.empty true).size,
      D.loops = 1 ∧ D.arc (inl (0, (0 : Fin 2))) = inl (0, (1 : Fin 2)) ∧
        D.IsShaded (.marked 1) (.empty true) := by
  refine ⟨turnbacks 1 0 1, rfl, rfl, fun a b h => (b.2 : Fin 0).elim0, fun _ i j hi _ => ?_⟩
  rw [gapShade_exposed (.marked 1) i fun u hu => hi u _ rfl hu]
  rfl

/-- Turnbacks on both circles of `[1]` are shaded, whatever the parities at their two ends. -/
theorem exists_isShaded_turnbacks :
    ∃ D : Diagram (ShadedObj.marked 1).size (ShadedObj.marked 1).size,
      D.IsShaded (.marked 1) (.marked 1) ∧
        D.arc (inr (0, (0 : Fin 2))) = inr (0, (1 : Fin 2)) := by
  refine ⟨turnbacks 1 1 0, ⟨fun a b h => Sum.inl_ne_inr h |>.elim, fun _ i j hi hj => ?_⟩,
    rfl⟩
  rw [gapShade_exposed (.marked 1) i fun u hu => hi u _ rfl hu,
    gapShade_exposed (.marked 1) j fun u hu => hj u _ rfl hu]
  rfl

/-- Shaded diagrams compose to shaded ones, also when closed curves arise around the hole, so with
the radial diagrams they form a category. -/
theorem isShaded_comp {x y z : ShadedObj} {E : Diagram y.size z.size} {D : Diagram x.size y.size}
    (hE : E.IsShaded y z) (hD : D.IsShaded x y) : (E.comp D).IsShaded x z :=
  hE.comp hD

/-- The reflection of a shaded diagram is shaded. -/
theorem isShaded_adjoint {x y : ShadedObj} {D : Diagram x.size y.size} (h : D.IsShaded x y) :
    D.adjoint.IsShaded y x := by
  refine ⟨fun a b hab => ?_, fun hL i j hi hj => ?_⟩
  · have e : D.arc (inr a) = inl b := by
      have := congrArg Sum.swap (show (D.arc (inr a)).swap = inr b from hab)
      rwa [Sum.swap_swap] at this
    refine (h.1 b a ?_).symm
    rw [← e, D.arc_arc]
  · have hL' : ∀ a, (D.arc (inl a)).isLeft := fun a => by
      rcases hb : D.arc (inl a) with b | b
      · rfl
      · have hr : D.arc (inr b) = inl a := by rw [← hb, D.arc_arc]
        have := hL b
        simp [Diagram.adjoint, hr] at this
    have := h.2 hL' j i (fun a b hab => hj a b (by simp [Diagram.adjoint, hab]))
      (fun a b hab => hi a b (by simp [Diagram.adjoint, hab]))
    rw [Bool.beq_comm]
    exact this

/-- `k` turns of `ρ` move every point by one whole period. -/
theorem rho_period (k : ℕ+) (u : Point (2 * (k : ℕ))) :
    (ShadedDiagram.rho k).1.arc (inl u) = inr (u.shift 2) ∧
      u.shift (2 * (k : ℕ)) = u.translate 1 :=
  ⟨rfl, Point.pos_injective (by simp [Point.pos_shift, Point.pos_translate])⟩

/-- Any two objects are joined by a shaded diagram. -/
theorem nonempty_shadedDiagram (x y : ShadedObj) : Nonempty (ShadedDiagram x y) :=
  exists_shadedDiagram x y

/-- The named shaded diagrams: the rotation moves points by two, the loops count one and two. -/
theorem named_values (k : ℕ+) (s : Bool) (u : Point (2 * (k : ℕ))) :
    (ShadedDiagram.rho k).1.arc (inl u) = inr (u.shift 2) ∧
      (ShadedDiagram.doubleLoop s).1.loops = 2 ∧ (ShadedDiagram.singleLoop s).1.loops = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The rotation by one point is a square root of `ρ`, powers of `ρ` turn by two points each, and
`k` of them make a whole turn. -/
theorem rho_composites (k : ℕ+) :
    (Diagram.rotation (ShadedObj.marked k).size 1).comp (Diagram.rotation _ 1) =
        (ShadedDiagram.rho k).1 ∧
      Diagram.LooselyEquivalent (Diagram.id _)
        (Diagram.rotation (ShadedObj.marked k).size (2 * (k : ℕ))) ∧
      ∀ m : ℤ, (ShadedDiagram.rho k).1.comp (Diagram.rotation _ (2 * m)) =
        Diagram.rotation _ (2 * (m + 1)) := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · rw [(Diagram.rotation_comp_rotation 1 1).1]; rfl
  · rw [← Diagram.rotation_zero]
    refine Diagram.rotation_looselyEquivalent ?_
    simp [ShadedObj.size, ShadedObj.weight]
  · show (Diagram.rotation _ 2).comp _ = _
    rw [(Diagram.rotation_comp_rotation (2 * m) 2).1]
    ring_nf

/-- The double loop is a single loop followed by a single loop of the other shading. -/
theorem doubleLoop_eq_comp_singleLoop (s : Bool) :
    (ShadedDiagram.doubleLoop s).1 =
      (ShadedDiagram.singleLoop !s).1.comp (ShadedDiagram.singleLoop s).1 :=
  (Diagram.comp_concentric_eq rfl rfl).symm

/-- Composing the two single loops erases nothing and does not give the radial diagram. -/
theorem singleLoop_comp_singleLoop (s : Bool) :
    (ShadedDiagram.singleLoop !s).1.circles (ShadedDiagram.singleLoop s).1 = 0 ∧
      (ShadedDiagram.doubleLoop s).1 ≠ Diagram.id 0 := by
  refine ⟨by cases s <;> decide, fun h => ?_⟩
  exact absurd (congrArg Diagram.loops h)
    (by simp [ShadedDiagram.doubleLoop, Diagram.concentric, Diagram.id])

/-- The reflection of `ρ` turns the other way and undoes it. -/
theorem rho_adjoint (k : ℕ+) :
    (ShadedDiagram.rho k).1.adjoint = Diagram.rotation _ (-2) ∧
      (ShadedDiagram.rho k).1.comp (Diagram.rotation _ (-2)) = Diagram.id _ := by
  refine ⟨Diagram.ext (funext fun x => ?_) rfl, ?_⟩
  · rcases x with x | x <;>
      simp [Diagram.adjoint, ShadedDiagram.rho, Diagram.rotation, Diagram.shiftInner, Diagram.id,
        Boundary.shiftInner]
  · exact ((Diagram.rotation_comp_rotation (-2) 2).1).trans
      ((congrArg _ (add_neg_cancel _)).trans (Diagram.rotation_zero))

/-- `ρ` generates the shaded diagrams from `[k]` to itself all of whose curves join the two
circles: they are the rotations by even numbers of points. -/
theorem rho_generates (k : ℕ+) (D : ShadedDiagram (.marked k) (.marked k))
    (h : D.1.throughCount = (ShadedObj.marked k).size) :
    ∃ j : ℤ, D.1 = Diagram.rotation _ (2 * j) := by
  obtain ⟨c, hc⟩ := D.1.exists_eq_rotation (Nat.mul_pos Nat.two_pos k.pos) h
  obtain ⟨j, rfl⟩ : (2 : ℤ) ∣ c := by
    let u : Point (ShadedObj.marked k).size := (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
    have h' := D.2.1 u (u.shift c) (by rw [hc]; rfl)
    rw [Point.pos_shift] at h'
    simp [ShadedObj.gapShade, u, Point.pos] at h'
    omega
  exact ⟨j, hc⟩

/-- On circles with `2k` and `2l` points and a curve between them the checkerboard diagrams are
the diagrams of the shaded category. -/
theorem checkerboard_iff_isShaded (k l : ℕ+)
    (D : Diagram (ShadedObj.marked k).size (ShadedObj.marked l).size)
    {a : Point (ShadedObj.marked k).size} {b : Point (ShadedObj.marked l).size}
    (h : D.arc (inl a) = inr b) :
    DiagramSanity.checkerboard D ↔ D.IsShaded (.marked k) (.marked l) := by
  refine ⟨fun H => ⟨fun a' b' h' => ?_, fun hL => ?_⟩, fun H => (DiagramSanity.checkerboard_iff D h).2 ?_⟩
  · have e := H.1 a' b' h'
    rw [Int.even_iff] at e
    simp only [ShadedObj.gapShade, decide_eq_decide]
    omega
  · exact absurd (hL a) (by rw [h]; simp)
  · have e := H.1 a b h
    simp only [ShadedObj.gapShade, decide_eq_decide] at e
    rw [Int.even_iff]
    omega

end AnnularTL.ShadedSanity
