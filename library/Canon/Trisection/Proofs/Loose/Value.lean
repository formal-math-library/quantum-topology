/-
The value of a loose system of coloured curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.AddCurve
import Canon.Lemmas.HandleCalculus.CCC.Marking.Value
import Canon.Trisection.Proofs.Loose.Transform

/-!
# The value of a loose system

The value of a loose system is that of any marking of it.  For a triplet of involutory Hopf
algebras with cotraces it depends only on the points of the curves and is multiplied by a counit
when a curve without crossings joins.

## Main definitions and results

* `HandleCalculus.IsBracketInput`, `HandleCalculus.HasLooseValue`, `HandleCalculus.colourFactor`.
* `HandleCalculus.HasLooseValue.unique`, `HandleCalculus.HasLooseValue.congr_range`.
* `HandleCalculus.HasLooseValue.addCurve`.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The pairings and elements with which the value of curves is invariant: a triplet of
involutory Hopf algebras with cotraces. -/
structure IsBracketInput (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) : Prop where
  /-- The pairings form a triplet. -/
  isTriplet : Hopf.IsTriplet P Q R
  /-- The first algebra is involutory. -/
  involutoryA : Hopf.IsInvolutory k A
  /-- The second algebra is involutory. -/
  involutoryB : Hopf.IsInvolutory k B
  /-- The third algebra is involutory. -/
  involutoryC : Hopf.IsInvolutory k C
  /-- The first element is a cotrace. -/
  cotraceA : IsCotrace k ΛA
  /-- The second element is a cotrace. -/
  cotraceB : IsCotrace k ΛB
  /-- The third element is a cotrace. -/
  cotraceC : IsCotrace k ΛC

/-- The counit of the element of a colour: the factor of a curve without crossings. -/
def colourFactor (ΛA : A) (ΛB : B) (ΛC : C) (c : Fin 3) : k :=
  ![Coalgebra.counit (R := k) ΛA, Coalgebra.counit ΛB, Coalgebra.counit ΛC] c

variable {I I' : Type*} {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- The number `z` is the value of a marking of the curves `γ` of colours `col`. -/
def HasLooseValue [Finite I] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) (o : ManifoldOrientation (𝓡 2) F)
    (col : I → Fin 3) (γ : I → SimpleClosedCurve (𝓡 2) F) (z : k) : Prop :=
  ∃ (X : Type) (_ : Finite X) (M : Marking col X) (pt : X → F),
    IsMarkingOf o γ M pt ∧ M.value P Q R ΛA ΛB ΛC = z

variable [T2Space F] [Finite I] [Finite I'] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B} {ΛC : C} {o : ManifoldOrientation (𝓡 2) F}
  {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F} {z w : k}

/-- A loose system has a value. -/
theorem IsLooseSystem.exists_hasLooseValue (hl : IsLooseSystem col γ)
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) (o : ManifoldOrientation (𝓡 2) F) :
    ∃ z, HasLooseValue P Q R ΛA ΛB ΛC o col γ z := by
  obtain ⟨X, hX, M, pt, hM, -⟩ := hl.exists_isMarkingOf o fun _ => 0
  exact ⟨_, X, hX, M, pt, hM, rfl⟩

omit [T2Space F] in
/-- A loose system has one value. -/
theorem HasLooseValue.unique (hb : IsBracketInput P Q R ΛA ΛB ΛC) (hl : IsLooseSystem col γ)
    (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) (h' : HasLooseValue P Q R ΛA ΛB ΛC o col γ w) :
    z = w := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, _, N, pt', hN, rfl⟩ := h'
  exact (Marking.Related.value_eq P Q R ΛA ΛB ΛC hb.isTriplet hb.involutoryA hb.involutoryB
    hb.involutoryC hb.cotraceA hb.cotraceB hb.cotraceC (hM.related hl hN)).symm

/-- The value depends only on the points of the curves. -/
theorem HasLooseValue.congr_range (hb : IsBracketInput P Q R ΛA ΛB ΛC) (hl : IsLooseSystem col γ)
    (hr : ∀ i, (γ' i).range = (γ i).range) (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o col γ' z := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, _, N, pt', hN, -⟩ := (hl.of_range_eq hr).exists_isMarkingOf o fun _ => 0
  exact ⟨Y, inferInstance, N, pt', hN,
    Marking.Related.value_eq P Q R ΛA ΛB ΛC hb.isTriplet hb.involutoryA
    hb.involutoryB hb.involutoryC hb.cotraceA hb.cotraceB hb.cotraceC
    (hM.related_of_range_eq hl hr hN)⟩

omit [T2Space F] in
/-- The value does not see the numbering of the curves. -/
theorem HasLooseValue.comp_equiv {col' : I' → Fin 3} {δ : I' → SimpleClosedCurve (𝓡 2) F}
    (σ : I ≃ I') (hcol : ∀ i, col' (σ i) = col i) (hγ : ∀ i, δ (σ i) = γ i)
    (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o col' δ z := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  let N : Marking col' X :=
    { miss := M.miss
      curve := fun x d => σ (M.curve x d)
      time := M.time
      sign := M.sign
      col_curve := fun x d hd => (hcol _).trans (M.col_curve x d hd)
      time_inj := fun x y d hx hy hc ht => M.time_inj x y d hx hy (σ.injective hc) ht }
  have hon : ∀ {x i}, N.On x (σ i) ↔ M.On x i := fun {x i} => by
    simp [Marking.On, N, hcol]
  have hpos : ∀ {x i}, N.pos x (σ i) = M.pos x i := fun {x i} => by simp [Marking.pos, N, hcol]
  refine ⟨X, inferInstance, N, pt, ⟨hM.injective, fun x i hx => ?_, fun x i hx => ?_,
    fun i i' z hne hi hi' => ?_, fun i x y hx hy => ?_, fun x => (hM.sign_iff x).trans ?_⟩,
    Marking.value_eq_of_equiv P Q R ΛA ΛB ΛC σ hcol (Equiv.refl X) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) fun i x y _ _ hlt => by rwa [Equiv.refl_apply, Equiv.refl_apply, hpos,
        hpos]⟩
  · obtain ⟨i, rfl⟩ := σ.surjective i
    rw [hγ, hpos]
    exact hM.apply_pos x i (hon.1 hx)
  · obtain ⟨i, rfl⟩ := σ.surjective i
    exact hon.2 (hM.on_of_mem x i (hγ i ▸ hx))
  · obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨i', rfl⟩ := σ.surjective i'
    exact hM.exists_crossing i i' z (hcol i ▸ hcol i' ▸ hne) (hγ i ▸ hi) (hγ i' ▸ hi')
  · obtain ⟨i, rfl⟩ := σ.surjective i
    rw [hpos, hpos]
    exact hM.windowed i x y (hon.1 hx) (hon.1 hy)
  · simp [N, hγ]

omit [T2Space F] in
/-- A curve without crossings that joins multiplies the value by the counit of its colour. -/
theorem HasLooseValue.addCurve (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) (c : Fin 3)
    {S : SimpleClosedCurve (𝓡 2) F} (hS : ∀ i, Disjoint S.range (γ i).range) :
    HasLooseValue P Q R ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim S γ)
      (colourFactor ΛA ΛB ΛC c * z) := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  have hoff : ∀ x, pt x ∉ S.range := fun x hx => by
    obtain ⟨ne1, -, -⟩ := add_one_ne (M.miss x)
    exact disjoint_left.1 (hS _) hx (hM.on_iff.1 (Marking.on_curve ne1))
  refine ⟨X, inferInstance, M.addCurve c, pt, ⟨hM.injective, fun x i hx => ?_, fun x i hx => ?_,
    fun i i' z hne hi hi' => ?_, fun i x y hx hy => ?_, fun x => hM.sign_iff x⟩,
    Marking.value_addCurve P Q R ΛA ΛB ΛC M c⟩
  · rcases i with _ | i
    · exact absurd hx Marking.not_on_addCurve_none
    · exact hM.apply_pos x i (Marking.on_addCurve_some.1 hx)
  · rcases i with _ | i
    · exact absurd hx (hoff x)
    · exact Marking.on_addCurve_some.2 (hM.on_of_mem x i hx)
  · rcases i with _ | i <;> rcases i' with _ | i'
    · exact absurd rfl hne
    · exact absurd hi' (disjoint_left.1 (hS i') hi)
    · exact absurd hi (disjoint_left.1 (hS i) hi')
    · exact hM.exists_crossing i i' z hne hi hi'
  · rcases i with _ | i
    · exact absurd hx Marking.not_on_addCurve_none
    · exact hM.windowed i x y (Marking.on_addCurve_some.1 hx) (Marking.on_addCurve_some.1 hy)

end HandleCalculus

end
