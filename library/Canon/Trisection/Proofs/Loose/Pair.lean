/-
A pair of curves that cross once added to a loose system.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.AddPair
import Canon.Trisection.Proofs.Loose.Value

/-!
# A dual pair away from the other curves

A curve of the first and one of the second colour that cross once and meet no other curve keep a
loose system loose and multiply its value by the pairing of the two cotraces.

## Main results

* `HandleCalculus.IsLooseSystem.addPair`, `HandleCalculus.HasLooseValue.addPair`.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F} {a b : SimpleClosedCurve (𝓡 2) F}

/-- The curves with a further curve of the first and one of the second colour. -/
abbrev pairCurves
    (γ : I → SimpleClosedCurve (𝓡 2) F) (a b : SimpleClosedCurve (𝓡 2) F) :
    Option (Option I) → SimpleClosedCurve (𝓡 2) F :=
  fun i => i.elim a fun j => j.elim b γ

/-- A transverse pair away from the other curves keeps a system loose. -/
theorem IsLooseSystem.addPair (hl : IsLooseSystem col γ) (hab : a.IsTransverse b)
    (hba : b.IsTransverse a) (ha : ∀ i, Disjoint a.range (γ i).range)
    (hb : ∀ i, Disjoint b.range (γ i).range) :
    IsLooseSystem (Marking.pairCol col) (pairCurves γ a b) where
  disjoint i j hc hne := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first
      | exact absurd rfl hne
      | exact absurd hc (show (0 : Fin 3) ≠ 1 by decide)
      | exact absurd hc (show (1 : Fin 3) ≠ 0 by decide)
      | exact ha _
      | exact hb _
      | exact (ha _).symm
      | exact (hb _).symm
      | exact hl.disjoint i j hc fun e => hne (by rw [e])
  transverse i j hc := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first
      | exact absurd rfl hc
      | exact hab
      | exact hba
      | exact hl.transverse i j hc
      | exact fun s t e => (disjoint_left.1 (ha _) ⟨s, rfl⟩ ⟨t, e.symm⟩).elim
      | exact fun s t e => (disjoint_left.1 (hb _) ⟨s, rfl⟩ ⟨t, e.symm⟩).elim
      | exact fun s t e => (disjoint_left.1 (ha _) ⟨t, rfl⟩ ⟨s, e⟩).elim
      | exact fun s t e => (disjoint_left.1 (hb _) ⟨t, rfl⟩ ⟨s, e⟩).elim
  noTriple i j l h₁ h₂ h₃ z hi hj hk := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rcases l with _ | _ | l
    all_goals first
      | exact h₁ rfl
      | exact h₂ rfl
      | exact h₃ rfl
      | exact disjoint_left.1 (ha _) hi hj
      | exact disjoint_left.1 (ha _) hi hk
      | exact disjoint_left.1 (ha _) hj hi
      | exact disjoint_left.1 (ha _) hj hk
      | exact disjoint_left.1 (ha _) hk hi
      | exact disjoint_left.1 (ha _) hk hj
      | exact disjoint_left.1 (hb _) hi hj
      | exact disjoint_left.1 (hb _) hi hk
      | exact disjoint_left.1 (hb _) hj hi
      | exact disjoint_left.1 (hb _) hj hk
      | exact disjoint_left.1 (hb _) hk hi
      | exact disjoint_left.1 (hb _) hk hj
      | exact hl.noTriple i j l h₁ h₂ h₃ z hi hj hk

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  [IsManifold (𝓡 2) ∞ F] [Finite I] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B} {ΛC : C} {o : ManifoldOrientation (𝓡 2) F} {z : k}

/-- A pair that crosses once and meets no other curve multiplies the value by the pairing of the
two cotraces. -/
theorem HasLooseValue.addPair (hin : IsBracketInput P Q R ΛA ΛB ΛC)
    (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) (ha : ∀ i, Disjoint a.range (γ i).range)
    (hb : ∀ i, Disjoint b.range (γ i).range) {p : F} (hp : a.range ∩ b.range = {p}) :
    HasLooseValue P Q R ΛA ΛB ΛC o (Marking.pairCol col) (pairCurves γ a b) (P ΛA ΛB * z) := by
  classical
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ a.range ∩ b.range := hp ▸ rfl
  let σ : ℤˣ := if IsPositivePair o p (a.velocity s) (b.velocity t) then 1 else -1
  have hoff : ∀ x, pt x ∉ a.range ∧ pt x ∉ b.range := fun x => by
    obtain ⟨ne1, -, -⟩ := add_one_ne (M.miss x)
    exact ⟨fun hx => disjoint_left.1 (ha _) hx (hM.on_iff.1 (Marking.on_curve ne1)),
      fun hx => disjoint_left.1 (hb _) hx (hM.on_iff.1 (Marking.on_curve ne1))⟩
  have hne : ∀ x, pt x ≠ p := fun x e => (hoff x).1 (e ▸ ⟨s, hs⟩)
  have hpa : ∀ i, p ∉ (γ i).range := fun i => disjoint_left.1 (ha i) ⟨s, hs⟩
  have key : ∀ w i, w ∈ a.range ∨ w ∈ b.range → w ∈ (γ i).range → False := fun w i hw hi =>
    hw.elim (fun hw => disjoint_left.1 (ha i) hw hi) fun hw => disjoint_left.1 (hb i) hw hi
  refine ⟨Option X, inferInstance, M.addPair σ s t, fun x => x.elim p pt,
    ⟨?_, fun x i hx => ?_, fun x i hx => ?_, fun i i' w hne hi hi' => ?_,
      fun i x y hx hy => ?_, fun x => ?_⟩, ?_⟩
  · rintro (_ | x) (_ | y) e
    exacts [rfl, absurd e.symm (hne y), absurd e (hne x), congrArg some (hM.injective e)]
  · rcases x with _ | x
    · rcases Marking.on_addPair_none.1 hx with rfl | rfl
      exacts [hs, ht]
    · obtain ⟨j, rfl, hj⟩ := Marking.on_addPair_some.1 hx
      exact hM.apply_pos x j hj
  · rcases x with _ | x
    · refine Marking.on_addPair_none.2 ?_
      rcases i with _ | _ | i
      exacts [.inl rfl, .inr rfl, absurd hx (hpa i)]
    · rcases i with _ | _ | i
      exacts [absurd hx (hoff x).1, absurd hx (hoff x).2,
        Marking.on_addPair_some.2 ⟨i, rfl, hM.on_of_mem x i hx⟩]
  · rcases i with _ | _ | i <;> rcases i' with _ | _ | i'
    all_goals first
      | exact absurd rfl hne
      | exact ⟨none, ((eq_singleton_iff_unique_mem.1 hp).2 w ⟨hi, hi'⟩).symm⟩
      | exact ⟨none, ((eq_singleton_iff_unique_mem.1 hp).2 w ⟨hi', hi⟩).symm⟩
      | exact (key w _ (.inl hi) hi').elim
      | exact (key w _ (.inr hi) hi').elim
      | exact (key w _ (.inl hi') hi).elim
      | exact (key w _ (.inr hi') hi).elim
      | obtain ⟨x, hx⟩ := hM.exists_crossing i i' w hne hi hi'
        exact ⟨some x, hx⟩
  · rcases x with _ | x <;> rcases y with _ | y
    · simp
    · obtain ⟨j, rfl, -⟩ := Marking.on_addPair_some.1 hy
      rcases Marking.on_addPair_none.1 hx with h | h <;> simp at h
    · obtain ⟨j, rfl, -⟩ := Marking.on_addPair_some.1 hx
      rcases Marking.on_addPair_none.1 hy with h | h <;> simp at h
    · obtain ⟨j, rfl, hj⟩ := Marking.on_addPair_some.1 hx
      obtain ⟨j', hj', hj''⟩ := Marking.on_addPair_some.1 hy
      obtain rfl : j = j' := by simpa using hj'
      exact hM.windowed j x y hj hj''
  · rcases x with _ | x
    · show σ = 1 ↔ IsPositivePair o p (a.velocity s) (b.velocity t)
      simp only [σ]
      split_ifs with h <;> simp [h]
    · exact hM.sign_iff x
  · rw [Marking.value_addPair]
    congr 2
    simp only [Trisection.Code.signMap]
    split_ifs
    · rfl
    · rw [hin.cotraceA.antipode_eq]

end HandleCalculus

end
