/-
Tests of the right-angled Coxeter group of a family of planes.
-/
import Canon.Lemmas.GroupTheory.RightAngledChamber
import Canon.Published3.Hyperbolic.ReflectionRepresentation
import Canon.Published3.Hyperbolic.RightAngledFamily.Sanity

/-!
# Tests of the reflection representation

* Two planes are joined by an edge when each is its own mirror image in the other; the graph of the
  regular ideal octahedron.
* The generators act as the reflections, and the isometries obtained are the reflection group.
* For a right-angled family the Coxeter group is the reflection group.
-/

namespace Published3.Hyperbolic.ReflectionRepresentationSanity

open Complex OrientedPlane
open _root_.Hyperbolic (Wall)

variable {ι : Type*} (u : ι → OrientedPlane)

/-! ### The graph -/

/-- The Lorentzian product of two planes is symmetric. -/
theorem lorentzProduct_comm (v w : OrientedPlane) : v.lorentzProduct w = w.lorentzProduct v := by
  simp only [lorentzProduct, mul_re, conj_re, conj_im]
  ring

/-- Two planes are joined by an edge exactly when the second one is its own mirror image in the
first one, with the same sides. -/
theorem adj_iff_reflect_eq (i j : ι) :
    (orthogonalityGraph u).Adj i j ↔ (u i).reflect (u j) = u j := by
  constructor
  · intro h
    have h : (u i).lorentzProduct (u j) = 0 := h
    ext <;> simp [reflect, h]
  · intro h
    by_contra h₀
    have h₀ : (u i).lorentzProduct (u j) ≠ 0 := h₀
    have ha : (u i).a = 0 := by simpa [reflect, h₀] using congrArg OrientedPlane.a h
    have hb : (u i).b = 0 := by simpa [reflect, h₀] using congrArg OrientedPlane.b h
    simpa [ha, hb] using (u i).normSq_sub_mul

/-- A face of the regular ideal octahedron is orthogonal to the three faces that have an edge in
common with it. -/
theorem adj_octahedron (x : Fin 4 ⊕ Fin 4) :
    (orthogonalityGraph RightAngledFamilySanity.octahedron).Adj (.inl 0) x ↔
      x = .inl 1 ∨ x = .inl 3 ∨ x = .inr 0 := by
  rcases x with x | x <;> fin_cases x <;>
    norm_num [orthogonalityGraph, RightAngledFamilySanity.octahedron, lorentzProduct] <;> decide

/-! ### The representation -/

/-- The generator of a plane acts as the reflection in the plane. -/
theorem coxeterHom_simple (i : ι) :
    coxeterHom u ((orthogonalityGraph u).coxeterMatrix.toCoxeterSystem.simple i) =
      (u i).reflection :=
  (orthogonalityGraph u).coxeterLift_simple _ _ _ i

/-- The isometries obtained are those of the reflection group. -/
theorem range_coxeterHom : (coxeterHom u).range = reflectionGroup u := by
  rw [MonoidHom.range_eq_map,
    ← (orthogonalityGraph u).coxeterMatrix.toCoxeterSystem.subgroup_closure_range_simple,
    MonoidHom.map_closure, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext (coxeterHom_simple u)))

variable {u} in
/-- **Poincaré's theorem for right-angled polyhedra**: different elements of the Coxeter group act
by different isometries. -/
theorem coxeterHom_injective (h : IsRightAngled u) : Function.Injective (coxeterHom u) := by
  obtain ⟨o, ho⟩ := h.nonempty
  let cs := (orthogonalityGraph u).coxeterMatrix.toCoxeterSystem
  let : MulAction (orthogonalityGraph u).coxeterMatrix.Group _root_.Hyperbolic.UpperHalfSpace :=
    MulAction.compHom _ (coxeterHom u)
  have hs : ∀ i p, cs.simple i • p = (u i).reflection p := fun i p =>
    congrArg (fun g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _ => g p) (coxeterHom_simple u i)
  have hv : ∀ i j p, (u i).side ((u j).reflection p) =
      (u i).side p - 2 * (u j).lorentzProduct (u i) * (u j).side p := fun i j p => by
    rw [side_eq, side_eq, side_eq, reflection_eq, Wall.value_refl]
    simp only [lorentzProduct, Wall.inner]
    ring
  have hadd : ∀ i j, (u i).lorentzProduct (u j) ≤ -1 → ∀ p, 0 < (u i).side p + (u j).side p := by
    intro i j hij p
    have := Wall.value_add_pos (u := ⟨(u i).a, (u i).b, (u i).d, (u i).normSq_sub_mul⟩)
      (v := ⟨(u j).a, (u j).b, (u j).d, (u j).normSq_sub_mul⟩) p hij (o := o) (by
        linarith [side_eq (u i) o, side_eq (u j) o, ho i, ho j])
    linarith [side_eq (u i) p, side_eq (u j) p]
  have hpush : ∀ i j, (u i).lorentzProduct (u j) ≤ -1 → ∀ p, 0 < (u j).side p →
      0 < (u i).side ((u j).reflection p) := by
    intro i j hij p hp
    rw [hv, lorentzProduct_comm]
    nlinarith [hadd i j hij p]
  have hf : RightAngledChamber.IsFamily cs.simple fun i => {p | 0 < (u i).side p} := by
    refine ⟨cs.simple_mul_simple_self, fun i j hij => ?_⟩
    rcases h.pairwise hij with h₀ | h₁
    · refine Or.inl ⟨(orthogonalityGraph u).commute_simple h₀, fun p hp => ?_⟩
      change 0 < (u i).side (cs.simple j • p)
      rw [hs, hv, lorentzProduct_comm, h₀, mul_zero, zero_mul, sub_zero]
      exact hp
    · refine Or.inr ⟨fun p hp => ?_, fun p hp => ?_⟩
      · change 0 < (u i).side (cs.simple j • p)
        rw [hs]
        exact hpush i j h₁ p hp
      · change 0 < (u j).side (cs.simple i • p)
        rw [hs]
        exact hpush j i (by rwa [lorentzProduct_comm]) p hp
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  refine (hf.eq_or_exists (w := w) (by
    rw [cs.subgroup_closure_range_simple]; trivial)).resolve_right ?_
  rintro ⟨i, hi⟩
  have h₁ := hi o ho
  have h₂ : w • o = o := congrArg (fun g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _ => g o) hw
  rw [h₂, hs, Set.mem_ofPred_eq, side_reflection] at h₁
  linarith [ho i]

end Published3.Hyperbolic.ReflectionRepresentationSanity
