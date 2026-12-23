/-
The curves of a trisection diagram as a loose system, and its data.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Trisection.CodeUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Trisection.Proofs.Loose.Value

/-!
# The loose system of a trisection diagram

The curves of a diagram, each run once in time one, form a loose system.  A marking of it gives
a trisection datum, so every diagram has one, and the contraction of any datum is the value of
the system.

## Main definitions and results

* `HandleCalculus.diagramCurve`, `HandleCalculus.isLooseSystem_diagramCurve`.
* `HandleCalculus.exists_isCode`: every diagram has a datum.
* `HandleCalculus.hasLooseValue_diagramCurve`: its contraction is the value of the system.
-/

open Set Function Module Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

section Circle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The velocity of an embedded circle run once in time one. -/
theorem velocity_ofCircle {f : Circle → F} (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f)
    (t : ℝ) :
    (SimpleClosedCurve.ofCircle f hf).velocity t =
      (2 * π) • Trisection.velocity f (2 * π * t) := by
  have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => f (Circle.exp θ)) (2 * π * t) :=
    (hf.isImmersion.contMDiff.comp contMDiff_circleExp).mdifferentiableAt (by simp)
  have hu : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h := (hg.hasMFDerivAt.comp t hu.hasFDerivAt.hasMFDerivAt).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun θ : ℝ => f (Circle.exp θ)) ∘ fun u => 2 * π * u) t
    (1 : ℝ) = _
  rw [h]
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun θ : ℝ => f (Circle.exp θ)) (2 * π * t))
    (show (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) (1 : ℝ) = (2 * π) • (1 : ℝ)
      by simp)).trans ?_
  exact map_smul _ _ _

end Circle

variable (T : Trisection.Diagram)

/-- The curves of a diagram, each run once in time one. -/
def diagramCurve (p : Σ _ : Fin 3, Fin T.genus) : SimpleClosedCurve (𝓡 2) T.surface.carrier :=
  SimpleClosedCurve.ofCircle (T.curve p.1 p.2)
    (T.isSmoothEmbedding p.1 p.2)

/-- The points of a curve of the system are those of the circle. -/
theorem range_diagramCurve (p : Σ _ : Fin 3, Fin T.genus) :
    (diagramCurve T p).range = range (T.curve p.1 p.2) :=
  SimpleClosedCurve.range_ofCircle _

/-- Curves of two colours have independent velocities at a common point. -/
theorem linearIndependent_velocity {p q : Σ _ : Fin 3, Fin T.genus} (hc : p.1 ≠ q.1) {s t : ℝ}
    (h : diagramCurve T p s = diagramCurve T q t) :
    LinearIndependent ℝ ![Trisection.velocity (T.curve p.1 p.2) (2 * π * s),
      Trisection.velocity (T.curve q.1 q.2) (2 * π * t)] :=
  T.transverse p.1 q.1 hc p.2 q.2 _ _ h

/-- The curves of a diagram form a loose system. -/
theorem isLooseSystem_diagramCurve :
    IsLooseSystem (Sigma.fst : (Σ _ : Fin 3, Fin T.genus) → Fin 3) (diagramCurve T) where
  disjoint := by
    rintro ⟨c, i⟩ ⟨c', j⟩ hc hne
    obtain rfl : c = c' := hc
    obtain ⟨e, H₁, H₂, he, -, hd⟩ := T.isTrisectionDiagram c
    rw [range_diagramCurve, range_diagramCurve, ← disjoint_image_iff he.injective,
      ← range_comp, ← range_comp]
    exact hd.lower_disjoint fun h => hne (congrArg _ h)
  transverse p q hc s t hst := by
    have hli := linearIndependent_velocity T hc hst
    have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
    rw [diagramCurve, diagramCurve, velocity_ofCircle, velocity_ofCircle, eq_top_iff, ← hspan,
      Submodule.span_le, Matrix.range_cons_cons_empty]
    have h0 : (2 * π) ≠ 0 := by positivity
    intro v hv
    rcases hv with rfl | rfl
    · exact (Submodule.smul_mem_iff _ h0).1 (Submodule.subset_span (mem_insert _ _))
    · exact (Submodule.smul_mem_iff _ h0).1
        (Submodule.subset_span (mem_insert_of_mem _ rfl))
  noTriple := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, l⟩ h₁ h₂ h₃ z hi hj hl
    simp only [range_diagramCurve] at hi hj hl
    have key : ∀ i j l, z ∈ range (T.curve 0 i) → z ∈ range (T.curve 1 j) →
        z ∉ range (T.curve 2 l) := fun i j l hi hj =>
      disjoint_left.1 (T.noTriple i j l) ⟨hi, hj⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact h₁ rfl
      | fin_cases c <;>
          first
          | exact h₂ rfl
          | exact h₃ rfl
          | exact key _ _ _ hi hj hl
          | exact key _ _ _ hi hl hj
          | exact key _ _ _ hj hi hl
          | exact key _ _ _ hj hl hi
          | exact key _ _ _ hl hi hj
          | exact key _ _ _ hl hj hi

variable {T}

/-- The sign of a frame of two curves of the system is the sign of their crossing. -/
theorem isCrossing_of_sign {p q : Σ _ : Fin 3, Fin T.genus} (hc : p.1 ≠ q.1) {s t : ℝ}
    {z : T.surface.carrier} (hs : diagramCurve T p s = z) (ht : diagramCurve T q t = z) {ε : ℤˣ}
    (hε : ε = 1 ↔ IsPositivePair T.surface.orientation.toOther z
      ((diagramCurve T p).velocity s) ((diagramCurve T q).velocity t)) :
    Trisection.IsCrossing T.surface.orientation (T.curve p.1 p.2) (T.curve q.1 q.2)
      (2 * π * s) (2 * π * t) ε := by
  have hst : diagramCurve T p s = diagramCurve T q t := hs.trans ht.symm
  refine ⟨hst, fun e he => ?_⟩
  have h0 : 2 * π ≠ 0 := by positivity
  have hli := linearIndependent_velocity T hc hst
  set v := Trisection.velocity (T.curve p.1 p.2) (2 * π * s)
  set w := Trisection.velocity (T.curve q.1 q.2) (2 * π * t)
  have hspan : Submodule.span ℝ {v, w} = ⊤ := by
    rw [← Matrix.range_cons_cons_empty]
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have he' : e.orientation = T.surface.orientation.toFun z := he.trans (congrArg _ hs)
  have hu := (e.is_basis_iff_det
    (v := ![v, w] ∘ Fin.cast finrank_euclideanSpace_fin)).1
    ⟨hli.comp _ (Fin.cast_injective _), by
      rw [show Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) =
          finCongr finrank_euclideanSpace_fin from rfl, (Equiv.surjective _).range_comp,
        Matrix.range_cons_cons_empty, hspan]⟩
  rw [IsPositivePair, diagramCurve, diagramCurve, velocity_ofCircle, velocity_ofCircle,
    Canon.isPositiveFrame_pair_smul_iff hspan h0 h0,
    iff_true_left (mul_pos Real.two_pi_pos Real.two_pi_pos),
    Manifold.Orientation.toOther_orient, ← he', Canon.Basis.isPositiveFrame_orientation] at hε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [Function.comp_def] using hε.1 rfl
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    exact lt_of_le_of_ne (not_lt.1 fun h => absurd (hε.2 h) (by decide)) hu.ne_zero

variable {X : Type} {M : Marking (Sigma.fst : (Σ _ : Fin 3, Fin T.genus) → Fin 3) X}
  {pt : X → T.surface.carrier}

/-- The crossings that miss the colour `m`, as the crossings of the systems `m + 1` and
`m + 2`. -/
theorem isPairCode_of_marking (hM : IsMarkingOf T.surface.orientation.toOther (diagramCurve T) M pt)
    (hwin : ∀ x p, M.On x p → M.pos x p ∈ Ico (0 : ℝ) (0 + 1)) {m a b : Fin 3} (ha : a = m + 1)
    (hb : b = m + 2) {n : ℕ} {A B : Type*} (e : Fin n ≃ {x // M.miss x = m})
    {La : Fin T.genus → List A} {Lb : Fin T.genus → List B} {ιa : Fin n → A} {ιb : Fin n → B}
    {pa : A → ℝ} {pb : B → ℝ} (hpa : ∀ x, pa (ιa x) = 2 * π * M.time (e x) a)
    (hpb : ∀ x, pb (ιb x) = 2 * π * M.time (e x) b)
    (hLa : ∀ i x, ιa x ∈ La i ↔ M.On (e x) ⟨a, i⟩)
    (hLb : ∀ j x, ιb x ∈ Lb j ↔ M.On (e x) ⟨b, j⟩) :
    Trisection.IsPairCode T.surface.orientation (T.curve a) (T.curve b) La Lb ιa ιb pa pb
      fun x => M.sign (e x) := by
  subst ha hb
  obtain ⟨-, -, ne12⟩ := add_one_ne m
  refine ⟨fun i j x hi hj => ?_, fun i j s hs t ht hst => ?_⟩
  · rw [hLa] at hi
    rw [hLb] at hj
    have h := isCrossing_of_sign (T := T) (p := ⟨m + 1, i⟩) (q := ⟨m + 2, j⟩) ne12
      (hM.apply_pos _ _ hi) (hM.apply_pos _ _ hj) (ε := M.sign (e x)) (by
        have hsg := hM.sign_iff (e x).1
        rw [(e x).2, show M.curve (e x).1 (m + 1) = ⟨m + 1, i⟩ from hi.2,
          show M.curve (e x).1 (m + 2) = ⟨m + 2, j⟩ from hj.2] at hsg
        exact hsg)
    rw [hpa, hpb]
    exact h
  · have key : ∀ c k, ∀ u ∈ Ico (0 : ℝ) (2 * π), ∀ x, M.On x ⟨c, k⟩ →
        T.curve c k (Circle.exp u) = pt x → 2 * π * M.time x c = u := by
      intro c k u hu x hx hxu
      have h2 : (0 : ℝ) < 2 * π := by positivity
      have heq : diagramCurve T ⟨c, k⟩ (M.pos x ⟨c, k⟩) = diagramCurve T ⟨c, k⟩ (u / (2 * π)) := by
        rw [hM.apply_pos x _ hx, diagramCurve, SimpleClosedCurve.ofCircle_apply,
          mul_div_cancel₀ _ h2.ne', hxu]
      obtain ⟨z, hz⟩ := (diagramCurve T ⟨c, k⟩).injective_mod _ _ heq
      have hw := hwin x _ hx
      have hd : u / (2 * π) ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 h2.le, (div_lt_one h2).2 hu.2⟩
      obtain rfl : z = 0 := by
        have h₁ : (-1 : ℝ) < z := by linarith [hd.1, hw.2]
        have h₂ : (z : ℝ) < 1 := by linarith [hd.2, hw.1]
        have : (-1 : ℤ) < z := by exact_mod_cast h₁
        have : z < 1 := by exact_mod_cast h₂
        omega
      rw [Int.cast_zero, add_zero] at hz
      rw [show M.time x c = M.pos x ⟨c, k⟩ from rfl, ← hz, mul_div_cancel₀ _ h2.ne']
    have hmi : T.curve (m + 1) i (Circle.exp s) ∈ (diagramCurve T ⟨m + 1, i⟩).range := by
      rw [range_diagramCurve]
      exact mem_range_self _
    have hmj : T.curve (m + 1) i (Circle.exp s) ∈ (diagramCurve T ⟨m + 2, j⟩).range := by
      rw [range_diagramCurve, hst]
      exact mem_range_self _
    obtain ⟨x, hx⟩ := hM.exists_crossing ⟨m + 1, i⟩ ⟨m + 2, j⟩ _ ne12 hmi hmj
    have hxi := hM.on_of_mem x _ (hx.symm ▸ hmi)
    have hxj := hM.on_of_mem x _ (hx.symm ▸ hmj)
    have hm : M.miss x = m :=
      (by decide : ∀ μ m : Fin 3, m + 1 ≠ μ → m + 2 ≠ μ → μ = m) _ _ hxi.1 hxj.1
    refine ⟨e.symm ⟨x, hm⟩, ?_, ?_, ?_, ?_⟩
    · rw [hLa, Equiv.apply_symm_apply]; exact hxi
    · rw [hLb, Equiv.apply_symm_apply]; exact hxj
    · rw [hpa, Equiv.apply_symm_apply]; exact key _ i s hs x hxi hx.symm
    · rw [hpb, Equiv.apply_symm_apply]; exact key _ j t ht x hxj (hst.symm.trans hx.symm)

/-- Renaming keeps that every member occurs once. -/
theorem once_map {g : ℕ} {A B : Type*} (f : A ≃ B) {L : Fin g → List A}
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) :
    (List.ofFn fun i => (L i).map f).flatten.Nodup ∧
      ∀ y, y ∈ (List.ofFn fun i => (L i).map f).flatten := by
  rw [show (List.ofFn fun i => (L i).map f).flatten = (List.ofFn L).flatten.map f by
    rw [List.map_flatten, List.map_ofFn]; rfl]
  exact ⟨h.1.map f.injective, fun y => List.mem_map.2 ⟨f.symm y, h.2 _, f.apply_symm_apply y⟩⟩

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C]

variable (T)

/-- Every diagram has a datum that lists the crossings of a marking of its curves. -/
theorem exists_isCode_marking :
    ∃ (X : Type) (_ : Finite X) (M : Marking (Sigma.fst : (Σ _ : Fin 3, Fin T.genus) → Fin 3) X)
      (pt : X → T.surface.carrier) (D : Trisection.Code T.genus)
      (eAB : Fin D.numAB ≃ {x // M.miss x = 2}) (eBC : Fin D.numBC ≃ {x // M.miss x = 0})
      (eCA : Fin D.numCA ≃ {x // M.miss x = 1}),
      IsMarkingOf T.surface.orientation.toOther (diagramCurve T) M pt ∧ Trisection.IsCode T D ∧
      (∀ i, (D.curveA i).map (Sum.elim (fun x => (eAB x).1) fun z => (eCA z).1) =
        M.curveList ⟨0, i⟩) ∧
      (∀ i, (D.curveB i).map (Sum.elim (fun x => (eAB x).1) fun y => (eBC y).1) =
        M.curveList ⟨1, i⟩) ∧
      (∀ i, (D.curveC i).map (Sum.elim (fun y => (eBC y).1) fun z => (eCA z).1) =
        M.curveList ⟨2, i⟩) ∧
      (∀ x, M.sign (eAB x).1 = D.signAB x) ∧ (∀ x, M.sign (eBC x).1 = D.signBC x) ∧
      ∀ x, M.sign (eCA x).1 = D.signCA x := by
  obtain ⟨X, hX, M, pt, hM, hwin⟩ :=
    (isLooseSystem_diagramCurve T).exists_isMarkingOf T.surface.orientation.toOther fun _ => 0
  let e : ∀ m, Fin (Nat.card {x // M.miss x = m}) ≃ {x // M.miss x = m} := fun m =>
    (Finite.equivFin _).symm
  let D : Trisection.Code T.genus :=
    { numAB := Nat.card {x // M.miss x = 2}
      numBC := Nat.card {x // M.miss x = 0}
      numCA := Nat.card {x // M.miss x = 1}
      curveA := fun i => (M.curveWord 2 1 ⟨0, i⟩).map ((e 2).symm.sumCongr (e 1).symm)
      curveB := fun i => (M.curveWord 2 0 ⟨1, i⟩).map ((e 2).symm.sumCongr (e 0).symm)
      curveC := fun i => (M.curveWord 0 1 ⟨2, i⟩).map ((e 0).symm.sumCongr (e 1).symm)
      signAB := fun x => M.sign (e 2 x)
      signBC := fun x => M.sign (e 0 x)
      signCA := fun x => M.sign (e 1 x)
      curveA_once := once_map _ (M.once_curveWord (by decide) (by decide) (by decide)
        (Equiv.sigmaSubtype (β := fun _ => Fin T.genus) 0).symm)
      curveB_once := once_map _ (M.once_curveWord (by decide) (by decide) (by decide)
        (Equiv.sigmaSubtype (β := fun _ => Fin T.genus) 1).symm)
      curveC_once := once_map _ (M.once_curveWord (by decide) (by decide) (by decide)
        (Equiv.sigmaSubtype (β := fun _ => Fin T.genus) 2).symm) }
  have hmem : ∀ {a b c : Fin 3}, a ≠ b → c ≠ a → c ≠ b → ∀ i (s : Fin _ ⊕ Fin _),
      s ∈ (M.curveWord a b ⟨c, i⟩).map ((e a).symm.sumCongr (e b).symm) ↔
        M.On (Sum.elim (fun x => (e a x).1) (fun x => (e b x).1) s) ⟨c, i⟩ := by
    intro a b c hab hca hcb i s
    rw [List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Marking.mem_curveWord hab hca hcb] at hs
      cases s <;> simpa [Marking.forget] using hs
    · intro hs
      refine ⟨Sum.map (e a) (e b) s, ?_, by cases s <;> simp⟩
      rw [Marking.mem_curveWord hab hca hcb]
      cases s <;> exact hs
  have hpair : ∀ {a b c : Fin 3}, a ≠ b → c ≠ a → c ≠ b → ∀ i,
      ((M.curveWord a b ⟨c, i⟩).map ((e a).symm.sumCongr (e b).symm)).Pairwise fun x y =>
        2 * π * M.time (Sum.elim (fun x => (e a x).1) (fun x => (e b x).1) x) c <
          2 * π * M.time (Sum.elim (fun x => (e a x).1) (fun x => (e b x).1) y) c := by
    intro a b c hab hca hcb i
    have hp := Marking.pairwise_curveList (M := M) (i := (⟨c, i⟩ : Σ _ : Fin 3, Fin T.genus))
    rw [← Marking.map_forget_curveWord hab hca hcb, List.pairwise_map] at hp
    refine List.pairwise_map.2 (hp.imp fun {x y} h => ?_)
    have h2 : (0 : ℝ) < 2 * π := by positivity
    refine mul_lt_mul_of_pos_left ?_ h2
    cases x <;> cases y <;> simpa [Marking.pos, Marking.forget] using h
  have hrange : ∀ {a b c : Fin 3}, c ≠ a → c ≠ b →
      ∀ s : Fin (Nat.card {x // M.miss x = a}) ⊕ Fin (Nat.card {x // M.miss x = b}),
      2 * π * M.time (Sum.elim (fun x => (e a x).1) (fun x => (e b x).1) s) c ∈
        Ico (0 : ℝ) (2 * π) := by
    intro a b c hca hcb s
    set x := Sum.elim (fun x => (e a x).1) (fun x => (e b x).1) s
    have hc : c ≠ M.miss x := by
      rcases s with s | s
      · exact fun h => hca (h.trans (e a s).2)
      · exact fun h => hcb (h.trans (e b s).2)
    have hw := hwin x _ (Marking.on_curve hc)
    rw [Marking.pos_curve hc] at hw
    have h2 : (0 : ℝ) < 2 * π := by positivity
    exact ⟨mul_nonneg h2.le hw.1, by nlinarith [hw.2]⟩
  have hforget : ∀ {a b c : Fin 3}, a ≠ b → c ≠ a → c ≠ b → ∀ i,
      ((M.curveWord a b ⟨c, i⟩).map ((e a).symm.sumCongr (e b).symm)).map
        (Sum.elim (fun x => (e a x).1) fun x => (e b x).1) = M.curveList ⟨c, i⟩ := by
    intro a b c hab hca hcb i
    rw [List.map_map, ← Marking.map_forget_curveWord hab hca hcb]
    exact List.map_congr_left fun s _ => by cases s <;> simp [Marking.forget]
  refine ⟨X, hX, M, pt, D, e 2, e 0, e 1, hM,
    ⟨fun s => 2 * π * M.time (Sum.elim (fun x => (e 2 x).1) (fun x => (e 1 x).1) s) 0,
      fun s => 2 * π * M.time (Sum.elim (fun x => (e 2 x).1) (fun x => (e 0 x).1) s) 1,
      fun s => 2 * π * M.time (Sum.elim (fun x => (e 0 x).1) (fun x => (e 1 x).1) s) 2,
      hrange (by decide) (by decide), hrange (by decide) (by decide),
      hrange (by decide) (by decide), hpair (by decide) (by decide) (by decide),
      hpair (by decide) (by decide) (by decide), hpair (by decide) (by decide) (by decide),
      ?_, ?_, ?_⟩, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact isPairCode_of_marking hM hwin (m := 2) rfl rfl (e 2) (fun _ => rfl) (fun _ => rfl)
      (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · exact isPairCode_of_marking hM hwin (m := 0) rfl rfl (e 0) (fun _ => rfl) (fun _ => rfl)
      (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · exact isPairCode_of_marking hM hwin (m := 1) rfl rfl (e 1) (fun _ => rfl) (fun _ => rfl)
      (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · exact fun i => hforget (by decide) (by decide) (by decide) i
  · exact fun i => hforget (by decide) (by decide) (by decide) i
  · exact fun i => hforget (by decide) (by decide) (by decide) i

/-- Every diagram has a datum. -/
theorem exists_isCode : ∃ D, Trisection.IsCode T D := by
  obtain ⟨-, -, -, -, D, -, -, -, -, hD, -⟩ := exists_isCode_marking T
  exact ⟨D, hD⟩

variable {T}

/-- The contraction of a datum of a diagram is the value of the curves of the diagram. -/
theorem hasLooseValue_diagramCurve {D : Trisection.Code T.genus} (hD : Trisection.IsCode T D)
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) :
    HasLooseValue P Q R ΛA ΛB ΛC T.surface.orientation.toOther Sigma.fst (diagramCurve T)
      (D.stateSum P Q R ΛA ΛB ΛC) := by
  obtain ⟨X, _, M, pt, D', eAB, eBC, eCA, hM, hD', hA, hB, hC, sA, sB, sC⟩ :=
    exists_isCode_marking T
  refine ⟨X, inferInstance, M, pt, hM, ?_⟩
  rw [Marking.value_eq_contraction P Q R ΛA ΛB ΛC D' eAB eBC eCA hA hB hC sA sB sC,
    contraction_eq_of_isCode hD hD']

end HandleCalculus

end
