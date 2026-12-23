import Canon.Topology.ThreeManifold.TuraevViro.Basic


noncomputable section

open QuantumGroup TuraevViro

universe u

namespace TuraevViroFaceAgreement

theorem trihedralCoefficient_swap_left (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j i k := by
  unfold trihedralCoefficient
  rw [show j + i + k = i + j + k by omega, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

theorem trihedralCoefficient_swap_right (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q i k j := by
  unfold trihedralCoefficient
  rw [show i + k + j = i + j + k by omega, show i + k - j = k + i - j by omega,
    show k + j - i = j + k - i by omega, show j + i - k = i + j - k by omega]
  ring

theorem trihedralCoefficient_swap_outer (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q k j i := by
  rw [trihedralCoefficient_swap_left q i j k, trihedralCoefficient_swap_right q j i k,
    trihedralCoefficient_swap_left q j k i]

theorem trihedralCoefficient_cycle (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j k i := by
  rw [trihedralCoefficient_swap_left q i j k, trihedralCoefficient_swap_right q j i k]

theorem trihedralCoefficient_cycle' (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q k i j := by
  rw [trihedralCoefficient_swap_right q i j k, trihedralCoefficient_swap_left q i k j]

theorem eq_succAbove_of_ne :
    ∀ b x₀ x₁ x₂ : Fin 4, x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ → x₀ ≠ b → x₁ ≠ b → x₂ ≠ b →
      (x₀ = b.succAbove 0 ∧ x₁ = b.succAbove 1 ∧ x₂ = b.succAbove 2) ∨
      (x₀ = b.succAbove 1 ∧ x₁ = b.succAbove 0 ∧ x₂ = b.succAbove 2) ∨
      (x₀ = b.succAbove 0 ∧ x₁ = b.succAbove 2 ∧ x₂ = b.succAbove 1) ∨
      (x₀ = b.succAbove 2 ∧ x₁ = b.succAbove 1 ∧ x₂ = b.succAbove 0) ∨
      (x₀ = b.succAbove 1 ∧ x₁ = b.succAbove 2 ∧ x₂ = b.succAbove 0) ∨
      (x₀ = b.succAbove 2 ∧ x₁ = b.succAbove 0 ∧ x₂ = b.succAbove 1) := by
  intro b x₀ x₁ x₂
  fin_cases b <;> fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> decide

theorem trihedralCoefficient_triangle (q : ℂˣ) (d : Sym2 (Fin 4) → ℕ) (b x₀ x₁ x₂ : Fin 4)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) (h₀ : x₀ ≠ b) (h₁ : x₁ ≠ b) (h₂ : x₂ ≠ b) :
    trihedralCoefficient q (d s(x₀, x₁)) (d s(x₁, x₂)) (d s(x₀, x₂)) =
      trihedralCoefficient q (d s(b.succAbove 0, b.succAbove 1))
        (d s(b.succAbove 1, b.succAbove 2)) (d s(b.succAbove 0, b.succAbove 2)) := by
  have e₁₀ : s(b.succAbove 1, b.succAbove 0) = s(b.succAbove 0, b.succAbove 1) := Sym2.eq_swap
  have e₂₁ : s(b.succAbove 2, b.succAbove 1) = s(b.succAbove 1, b.succAbove 2) := Sym2.eq_swap
  have e₂₀ : s(b.succAbove 2, b.succAbove 0) = s(b.succAbove 0, b.succAbove 2) := Sym2.eq_swap
  rcases eq_succAbove_of_ne b x₀ x₁ x₂ h₀₁ h₀₂ h₁₂ h₀ h₁ h₂ with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    simp only [e₁₀, e₂₁, e₂₀] <;>
    first
    | exact trihedralCoefficient_swap_left q _ _ _
    | exact trihedralCoefficient_swap_right q _ _ _
    | exact trihedralCoefficient_swap_outer q _ _ _
    | exact trihedralCoefficient_cycle q _ _ _
    | exact trihedralCoefficient_cycle' q _ _ _

end TuraevViroFaceAgreement

namespace TetrahedralGluing

variable {τ : Type u} (g : TetrahedralGluing τ)

theorem face_mk_eq_mk_iff (x y : τ × Fin 4) :
    (Quot.mk _ x : g.Face) = Quot.mk _ y ↔ y = x ∨ y = g.partner x := by
  constructor
  · intro h
    have hr := Quot.eqvGen_exact h
    clear h
    induction hr with
    | rel a b hab => exact Or.inr hab.symm
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, g.partner_partner])
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
      · exact Or.inl (by rw [h₂, h₁])
      · exact Or.inr (by rw [h₂, h₁])
      · exact Or.inr (by rw [h₂, h₁])
      · exact Or.inl (by rw [h₂, h₁, g.partner_partner])
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

theorem faceWeight_eq_faceWeight_partner (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4) :
    g.faceWeight q c t a = g.faceWeight q c (g.partner (t, a)).1 (g.partner (t, a)).2 := by
  classical
  set σ := g.vertexMap (t, a) with hσ
  set t' := (g.partner (t, a)).1 with ht'
  have ha' : (g.partner (t, a)).2 = σ a := (g.vertexMap_self (t, a)).symm
  rw [ha']
  let d : Sym2 (Fin 4) → ℕ := fun p =>
    if h : p.IsDiag then 0 else g.tetrahedronColoring c t ⟨p, h⟩
  have hd : ∀ (k l : Fin 4) (h : k ≠ l),
      g.tetrahedronColoring c t (tetrahedronEdge k l h) = d s(k, l) := by
    intro k l h
    simp only [d, Sym2.mk_isDiag_iff, h, dite_false]
    rfl
  have key : ∀ (k l : Fin 4) (h : k ≠ l), k ≠ a → l ≠ a →
      g.tetrahedronColoring c t' (tetrahedronEdge (σ k) (σ l) (σ.injective.ne h)) = d s(k, l) := by
    intro k l h hk hl
    rw [← hd k l h]
    simp only [tetrahedronColoring]
    congr 1
    symm
    apply Quot.sound
    refine ⟨a, ?_, rfl, ?_⟩
    · simp only [tetrahedronEdge, Sym2.mem_iff, not_or]
      exact ⟨Ne.symm hk, Ne.symm hl⟩
    · rfl
  have hne : ∀ i : Fin 3, σ.symm ((σ a).succAbove i) ≠ a := by
    intro i h
    have h' := congrArg σ h
    rw [Equiv.apply_symm_apply] at h'
    exact Fin.succAbove_ne (σ a) i h'
  have hinj : ∀ i j : Fin 3, i ≠ j → σ.symm ((σ a).succAbove i) ≠ σ.symm ((σ a).succAbove j) :=
    fun i j h => σ.symm.injective.ne (Fin.succAbove_right_injective.ne h)
  have hfe : ∀ (i j : Fin 3) (h : i ≠ j),
      g.tetrahedronColoring c t' (faceEdge (σ a) i j h) =
        d s(σ.symm ((σ a).succAbove i), σ.symm ((σ a).succAbove j)) := by
    intro i j h
    rw [← key _ _ (hinj i j h) (hne i) (hne j)]
    congr 1
    simp only [faceEdge, tetrahedronEdge, Equiv.apply_symm_apply]
  have hf : ∀ (i j : Fin 3) (h : i ≠ j),
      g.tetrahedronColoring c t (faceEdge a i j h) = d s(a.succAbove i, a.succAbove j) :=
    fun i j h => hd _ _ _
  simp only [faceWeight]
  rw [hfe, hfe, hfe, hf, hf, hf]
  exact (TuraevViroFaceAgreement.trihedralCoefficient_triangle q d a _ _ _ (hinj 0 1 (by decide))
    (hinj 0 2 (by decide)) (hinj 1 2 (by decide)) (hne 0) (hne 1) (hne 2)).symm

theorem faceWeight_out_mk (q : ℂˣ) (c : g.Edge → ℕ) (x : τ × Fin 4) :
    g.faceWeight q c (Quot.mk _ x : g.Face).out.1 (Quot.mk _ x : g.Face).out.2 =
      g.faceWeight q c x.1 x.2 := by
  obtain ⟨o, ho⟩ : ∃ o, (Quot.mk _ x : g.Face).out = o := ⟨_, rfl⟩
  have h : (Quot.mk _ o : g.Face) = Quot.mk _ x := ho ▸ Quot.out_eq _
  rw [ho]
  rcases (g.face_mk_eq_mk_iff _ _).1 h with h' | h'
  · rw [h']
  · rw [h']
    exact g.faceWeight_eq_faceWeight_partner q c o.1 o.2

end TetrahedralGluing
