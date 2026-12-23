import Canon.Topology.ThreeManifold.TuraevViro.Coloring


noncomputable section

open QuantumGroup TuraevViro

universe u

namespace QuantumGroup

theorem trihedralCoefficient_swap₁₂ (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j i k := by
  unfold trihedralCoefficient
  rw [show j + i + k = i + j + k by omega, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

theorem trihedralCoefficient_swap₂₃ (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q i k j := by
  unfold trihedralCoefficient
  rw [show i + k + j = i + j + k by omega, show i + k - j = k + i - j by omega,
    show k + j - i = j + k - i by omega, show j + i - k = i + j - k by omega]
  ring

theorem trihedralCoefficient_swap₁₃ (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q k j i := by
  rw [trihedralCoefficient_swap₁₂, trihedralCoefficient_swap₂₃, trihedralCoefficient_swap₁₂]

theorem trihedralCoefficient_rotate (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j k i := by
  rw [trihedralCoefficient_swap₁₂, trihedralCoefficient_swap₂₃]

theorem trihedralCoefficient_rotate' (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q k i j := by
  rw [trihedralCoefficient_swap₂₃, trihedralCoefficient_swap₁₂]

theorem trihedralCoefficient_comp_injective (q : ℂˣ) (x : Fin 3 → ℕ) {ρ : Fin 3 → Fin 3}
    (hρ : Function.Injective ρ) :
    trihedralCoefficient q (x (ρ 0)) (x (ρ 1)) (x (ρ 2)) =
      trihedralCoefficient q (x 0) (x 1) (x 2) := by
  have h01 : ρ 0 ≠ ρ 1 := hρ.ne (by decide)
  have h12 : ρ 1 ≠ ρ 2 := hρ.ne (by decide)
  have h02 : ρ 0 ≠ ρ 2 := hρ.ne (by decide)
  generalize ρ 0 = i at h01 h02 ⊢
  generalize ρ 1 = j at h01 h12 ⊢
  generalize ρ 2 = k at h12 h02 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h12
    | exact absurd rfl h02
    | rfl
    | exact trihedralCoefficient_swap₁₂ q _ _ _
    | exact trihedralCoefficient_swap₂₃ q _ _ _
    | exact trihedralCoefficient_swap₁₃ q _ _ _
    | exact trihedralCoefficient_rotate q _ _ _
    | exact trihedralCoefficient_rotate' q _ _ _

theorem trihedralCoefficient_perm (q : ℂˣ) (x : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    trihedralCoefficient q (x (π 0)) (x (π 1)) (x (π 2)) =
      trihedralCoefficient q (x 0) (x 1) (x 2) :=
  trihedralCoefficient_comp_injective q x π.injective

end QuantumGroup

namespace TuraevViro

def faceEdges (a : Fin 4) : Fin 3 → TetrahedronEdge :=
  ![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2]

theorem exists_faceEdges_eq (a : Fin 4) (e : TetrahedronEdge) (h : a ∉ (e : Sym2 (Fin 4))) :
    ∃ k, e = faceEdges a k := by
  have key : ∀ (a : Fin 4) (e : TetrahedronEdge), a ∉ (e : Sym2 (Fin 4)) →
      e = faceEdge a 0 1 ∨ e = faceEdge a 1 2 ∨ e = faceEdge a 0 2 := by
    decide
  rcases key a e h with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem faceEdges_injective (a : Fin 4) : Function.Injective (faceEdges a) := by
  have key : ∀ (a : Fin 4) (i j : Fin 3), faceEdges a i = faceEdges a j → i = j := by
    decide
  exact key a

theorem not_mem_faceEdges (a : Fin 4) (k : Fin 3) : a ∉ (faceEdges a k : Sym2 (Fin 4)) := by
  have key : ∀ (a : Fin 4) (k : Fin 3), a ∉ (faceEdges a k : Sym2 (Fin 4)) := by
    decide
  exact key a k

end TuraevViro

namespace TetrahedralGluing

variable {τ : Type u} (g : TetrahedralGluing τ)

theorem faceWeight_eq_of_injective (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4)
    (u : Fin 3 → TetrahedronEdge) (hu : Function.Injective u)
    (ha : ∀ i, a ∉ (u i : Sym2 (Fin 4))) :
    g.faceWeight q c t a = trihedralCoefficient q (c (Quot.mk g.EdgeGlued (t, u 0)))
      (c (Quot.mk g.EdgeGlued (t, u 1))) (c (Quot.mk g.EdgeGlued (t, u 2))) := by
  choose ρ hρ using fun i => exists_faceEdges_eq a (u i) (ha i)
  have hρi : Function.Injective ρ := fun i j hij => hu (by rw [hρ i, hρ j, hij])
  let x : Fin 3 → ℕ := fun k => c (Quot.mk g.EdgeGlued (t, faceEdges a k))
  have hx : ∀ i, c (Quot.mk g.EdgeGlued (t, u i)) = x (ρ i) := fun i => by rw [hρ i]
  rw [hx 0, hx 1, hx 2, trihedralCoefficient_comp_injective q x hρi]
  rfl

theorem faceWeight_partner_eq (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4) :
    g.faceWeight q c (g.partner (t, a)).1 (g.partner (t, a)).2 = g.faceWeight q c t a := by
  set σ := g.vertexMap (t, a) with hσ
  have hσa : σ a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  let u : Fin 3 → TetrahedronEdge := fun k =>
    ⟨(faceEdges a k : Sym2 (Fin 4)).map σ, by
      rw [Sym2.isDiag_map σ.injective]
      exact (faceEdges a k).2⟩
  have hu : Function.Injective u := fun i j hij =>
    faceEdges_injective a (Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val hij)))
  have ha : ∀ k, (g.partner (t, a)).2 ∉ (u k : Sym2 (Fin 4)) := by
    intro k hk
    obtain ⟨b, hb, hσb⟩ := Sym2.mem_map.mp hk
    rw [← hσa] at hσb
    exact not_mem_faceEdges a k (σ.injective hσb ▸ hb)
  have hglue : ∀ k, Quot.mk g.EdgeGlued (t, faceEdges a k) =
      Quot.mk g.EdgeGlued ((g.partner (t, a)).1, u k) := fun k =>
    Quot.sound ⟨a, not_mem_faceEdges a k, rfl, rfl⟩
  rw [faceWeight_eq_of_injective g q c _ _ u hu ha, ← hglue 0, ← hglue 1, ← hglue 2]
  rfl

theorem faceWeight_eq_of_partner_eq (q : ℂˣ) (c : g.Edge → ℕ) {t t' : τ} {a a' : Fin 4}
    (h : g.partner (t, a) = (t', a')) : g.faceWeight q c t a = g.faceWeight q c t' a' := by
  rw [← g.faceWeight_partner_eq q c t a, h]

def PairedFace : Type u := Quot fun x y : τ × Fin 4 => g.partner x = y

def pairedFace (t : τ) (a : Fin 4) : g.PairedFace :=
  Quot.mk (fun x y : τ × Fin 4 => g.partner x = y) (t, a)

def IsEdgeListOfFace (f : g.PairedFace) (e : Fin 3 → g.Edge) : Prop :=
  ∃ (t : τ) (a : Fin 4) (u : Fin 3 → TetrahedronEdge), g.pairedFace t a = f ∧
    Function.Injective u ∧ (∀ i, a ∉ (u i : Sym2 (Fin 4))) ∧
      ∀ i, e i = Quot.mk g.EdgeGlued (t, u i)

def IsPrintedFaceWeight (q : ℂˣ) (c : g.Edge → ℕ) (w : g.PairedFace → ℂ) : Prop :=
  ∀ (f : g.PairedFace) (e : Fin 3 → g.Edge), g.IsEdgeListOfFace f e →
    w f = trihedralCoefficient q (c (e 0)) (c (e 1)) (c (e 2))

def faceWeightOfFace (q : ℂˣ) (c : g.Edge → ℕ) : g.PairedFace → ℂ :=
  Quot.lift (fun x : τ × Fin 4 => g.faceWeight q c x.1 x.2) (by
    rintro ⟨t, a⟩ y rfl
    exact (g.faceWeight_partner_eq q c t a).symm)

theorem faceWeightOfFace_pairedFace (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4) :
    g.faceWeightOfFace q c (g.pairedFace t a) = g.faceWeight q c t a :=
  rfl

theorem exists_isEdgeListOfFace (f : g.PairedFace) : ∃ e, g.IsEdgeListOfFace f e := by
  induction f using Quot.ind with
  | mk x =>
    exact ⟨fun i => Quot.mk g.EdgeGlued (x.1, faceEdges x.2 i),
      x.1, x.2, faceEdges x.2, rfl, faceEdges_injective x.2, not_mem_faceEdges x.2, fun _ => rfl⟩

theorem isPrintedFaceWeight_iff (q : ℂˣ) (c : g.Edge → ℕ) (w : g.PairedFace → ℂ) :
    g.IsPrintedFaceWeight q c w ↔ w = g.faceWeightOfFace q c := by
  constructor
  · intro hw
    funext f
    obtain ⟨e, t, a, u, rfl, hu, ha, he⟩ := g.exists_isEdgeListOfFace f
    rw [hw _ e ⟨t, a, u, rfl, hu, ha, he⟩, faceWeightOfFace_pairedFace,
      g.faceWeight_eq_of_injective q c t a u hu ha, he 0, he 1, he 2]
  · rintro rfl f e ⟨t, a, u, rfl, hu, ha, he⟩
    rw [faceWeightOfFace_pairedFace, g.faceWeight_eq_of_injective q c t a u hu ha,
      he 0, he 1, he 2]

theorem faceWeight_eq_printed (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4)
    (e : Fin 3 → g.Edge) (he : g.IsEdgeListOfFace (g.pairedFace t a) e) :
    g.faceWeight q c t a = trihedralCoefficient q (c (e 0)) (c (e 1)) (c (e 2)) :=
  ((g.isPrintedFaceWeight_iff q c _).mpr rfl) _ e he

end TetrahedralGluing
