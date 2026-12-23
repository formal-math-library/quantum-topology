import Canon.Models.LinkingNumber.Laws
import Canon.Models.LinkingNumber.Local
import Canon.Models.LinkingNumber.Mirror
import Canon.Topology.Knot.Khovanov.Diagram

open Set Linking
open scoped unitInterval

namespace Khovanov.PlaneDiagram.TangencyArcs

variable {K : Set (ℝ × ℝ)}

def view : C((ℝ × ℝ) × ℝ, E) := ⟨fun P => (P.1.1, P.2, P.1.2), by fun_prop⟩

lemma view_sub_mem_ray {P Q : (ℝ × ℝ) × ℝ} :
    view P - view Q ∈ ray ↔ P.1 = Q.1 ∧ Q.2 ≤ P.2 := by
  simp only [view, ray, ContinuousMap.coe_mk, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub,
    sub_eq_zero, sub_nonneg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Prod.ext h1 h3, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨congrArg Prod.fst h, h2, congrArg Prod.snd h⟩

lemma view_injective : Function.Injective view := by
  intro P Q h
  simp only [view, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1

lemma view_sub_not_mem_ray {P Q : (ℝ × ℝ) × ℝ} (h : P.1 ≠ Q.1) : view P - view Q ∉ ray :=
  fun hr => h (view_sub_mem_ray.1 hr).1

lemma mem_interior_of_fix {H : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
    (hfix : ∀ y, y.1 ∉ interior K → H y = y) {y : (ℝ × ℝ) × ℝ} (hy : y.1 ∈ interior K) :
    (H y).1 ∈ interior K := by
  by_contra h
  have e : H y = y := H.injective (hfix _ h)
  exact h (by rw [e]; exact hy)

lemma fst_ne_of_fix {H : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
    (hfix : ∀ y, y.1 ∉ interior K → H y = y) {y z : (ℝ × ℝ) × ℝ} (hy : y.1 ∉ interior K)
    (hyz : y.1 ≠ z.1) : (H y).1 ≠ (H z).1 := by
  rw [hfix y hy]
  by_cases hz : z.1 ∈ interior K
  · exact fun h => hy (by rw [h]; exact mem_interior_of_fix hfix hz)
  · rwa [hfix z hz]

lemma symm_mem_Icc {ψ : ℝ ≃ₜ ℝ} (hψ : StrictMono ψ) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (u : I) :
    ψ.symm (ψ a₀ + u * (ψ b₀ - ψ a₀)) ∈ Icc a₀ b₀ := by
  have hle : ψ a₀ ≤ ψ b₀ := hψ.monotone hab
  have h0 : (0 : ℝ) ≤ u := u.2.1
  have h1 : (u : ℝ) ≤ 1 := u.2.2
  constructor
  · rw [← hψ.le_iff_le, ψ.apply_symm_apply]; nlinarith
  · rw [← hψ.le_iff_le, ψ.apply_symm_apply]; nlinarith

def viewArc (D : PlaneDiagram) (i : Fin D.n) (a b : ℝ) : C(I, E) :=
  ⟨fun u => view (D.toFun i (a + u * (b - a))), by
    have := (D.smooth i).continuous
    exact view.continuous.comp (this.comp (by fun_prop))⟩

def carried {D : PlaneDiagram} (H : I → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
    (hH : Continuous (fun p : I × ((ℝ × ℝ) × ℝ) => H p.1 p.2)) (i : Fin D.n) (ψ : ℝ ≃ₜ ℝ)
    (a b : ℝ) : C(I × I, E) :=
  ⟨fun p => view (H p.1 (D.toFun i (ψ.symm (a + p.2 * (b - a))))), by
    have hD := (D.smooth i).continuous
    have h2 : Continuous fun p : I × I => D.toFun i (ψ.symm (a + p.2 * (b - a))) :=
      hD.comp (ψ.symm.continuous.comp (by fun_prop))
    exact view.continuous.comp (hH.comp (continuous_fst.prodMk h2))⟩

theorem pass_carried_eq_zero {χ : C(I × I, E) → ℤ} (hχ : IsCount χ) {D D₁ : PlaneDiagram}
    (H : I → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
    (hH : Continuous (fun p : I × ((ℝ × ℝ) × ℝ) => H p.1 p.2))
    (h0 : H 0 = Homeomorph.refl _) (hfix : ∀ t y, y.1 ∉ interior K → H t y = y)
    (c₀ : Fin 2 → Fin D.n) (a₀ b₀ : Fin 2 → ℝ) (ψ : Fin 2 → ℝ ≃ₜ ℝ) (c : Fin 2 → Fin D₁.n)
    (hdisj : ∀ s ∈ Icc (a₀ 0) (b₀ 0), ∀ t ∈ Icc (a₀ 1) (b₀ 1),
      (D.toFun (c₀ 0) s).1 ≠ (D.toFun (c₀ 1) t).1)
    (hab : ∀ k, a₀ k ≤ b₀ k) (hψ : ∀ k, StrictMono (ψ k))
    (hendA : ∀ k, (D.toFun (c₀ k) (a₀ k)).1 ∉ interior K)
    (hendB : ∀ k, (D.toFun (c₀ k) (b₀ k)).1 ∉ interior K)
    (hcarry : ∀ k s, H 1 (D.toFun (c₀ k) s) = D₁.toFun (c k) (ψ k s)) :
    pass χ (viewArc D₁ (c 0) (ψ 0 (a₀ 0)) (ψ 0 (b₀ 0)))
      (viewArc D₁ (c 1) (ψ 1 (a₀ 1)) (ψ 1 (b₀ 1))) = 0 := by
  set A := carried (D := D) H hH (c₀ 0) (ψ 0) (ψ 0 (a₀ 0)) (ψ 0 (b₀ 0))
  set B := carried (D := D) H hH (c₀ 1) (ψ 1) (ψ 1 (a₀ 1)) (ψ 1 (b₀ 1))
  have mA := symm_mem_Icc (hψ 0) (hab 0)
  have mB := symm_mem_Icc (hψ 1) (hab 1)
  have e0 : ∀ k, (ψ k).symm (ψ k (a₀ k) + ((0 : I) : ℝ) * (ψ k (b₀ k) - ψ k (a₀ k))) = a₀ k :=
    fun k => by simp
  have e1 : ∀ k, (ψ k).symm (ψ k (a₀ k) + ((1 : I) : ℝ) * (ψ k (b₀ k) - ψ k (a₀ k))) = b₀ k :=
    fun k => by simp
  have hne : ∀ t u v, A (t, u) ≠ B (t, v) := by
    intro t u v h
    have h' := (H t).injective (view_injective h)
    exact hdisj _ (mA u) _ (mB v) (congrArg Prod.fst h')
  have hA : ∀ t v, A (t, 0) - B (t, v) ∉ ray ∧ A (t, 1) - B (t, v) ∉ ray := by
    intro t v
    constructor
    · refine view_sub_not_mem_ray (fst_ne_of_fix (hfix t) ?_ ?_)
      · show (D.toFun (c₀ 0) _).1 ∉ interior K
        rw [e0]; exact hendA 0
      · show (D.toFun (c₀ 0) _).1 ≠ _
        rw [e0]; exact hdisj _ ⟨le_rfl, hab 0⟩ _ (mB v)
    · refine view_sub_not_mem_ray (fst_ne_of_fix (hfix t) ?_ ?_)
      · show (D.toFun (c₀ 0) _).1 ∉ interior K
        rw [e1]; exact hendB 0
      · show (D.toFun (c₀ 0) _).1 ≠ _
        rw [e1]; exact hdisj _ ⟨hab 0, le_rfl⟩ _ (mB v)
  have hB : ∀ t u, A (t, u) - B (t, 0) ∉ ray ∧ A (t, u) - B (t, 1) ∉ ray := by
    intro t u
    constructor
    · refine view_sub_not_mem_ray (Ne.symm (fst_ne_of_fix (hfix t) ?_ ?_))
      · show (D.toFun (c₀ 1) _).1 ∉ interior K
        rw [e0]; exact hendA 1
      · show (D.toFun (c₀ 1) _).1 ≠ _
        rw [e0]; exact Ne.symm (hdisj _ (mA u) _ ⟨le_rfl, hab 1⟩)
    · refine view_sub_not_mem_ray (Ne.symm (fst_ne_of_fix (hfix t) ?_ ?_))
      · show (D.toFun (c₀ 1) _).1 ∉ interior K
        rw [e1]; exact hendB 1
      · show (D.toFun (c₀ 1) _).1 ≠ _
        rw [e1]; exact Ne.symm (hdisj _ (mA u) _ ⟨hab 1, le_rfl⟩)
  have key := Laws.pass_homotopy hχ A B hne (Or.inl hA) (Or.inl hB)
  have hL : pass χ (A.comp ⟨fun u => (0, u), by fun_prop⟩)
      (B.comp ⟨fun v => (0, v), by fun_prop⟩) = 0 := by
    refine Laws.pass_sep hχ _ _ fun u v h2 h1 => ?_
    have hx : ∀ k (r : ℝ), H 0 (D.toFun (c₀ k) r) = D.toFun (c₀ k) r := fun k r => by
      rw [h0]; rfl
    apply hdisj _ (mA u) _ (mB v)
    refine Prod.ext ?_ ?_
    · simpa [A, B, carried, view, hx] using h1
    · simpa [A, B, carried, view, hx] using h2
  have hR : ∀ k, (carried (D := D) H hH (c₀ k) (ψ k) (ψ k (a₀ k)) (ψ k (b₀ k))).comp
      ⟨fun u => (1, u), by fun_prop⟩ = viewArc D₁ (c k) (ψ k (a₀ k)) (ψ k (b₀ k)) := by
    intro k
    ext u : 1
    simp only [carried, viewArc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hcarry,
      Homeomorph.apply_symm_apply]
  rw [← hR 0, ← hR 1, ← key, hL]

end Khovanov.PlaneDiagram.TangencyArcs
