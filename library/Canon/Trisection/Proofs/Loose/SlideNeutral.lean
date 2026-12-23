/-
Neutral steps of the cut system of one colour.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Trisection.Proofs.Loose.General
import Canon.Trisection.Proofs.Loose.Redundant

/-!
# Neutral steps keep the value

The curves of one colour of a loose system may be replaced, without changing the value, by those of
a cut system joined to theirs by neutral steps, when the counit of the element of the colour is not
zero.  The intermediate systems need not be transverse to the other colours: they are moved by
isotopies.

## Main results

* `HandleCalculus.HasLooseValue.of_isotopy`.
* `HandleCalculus.IsLooseSystem.exists_isotopy_general`: disjoint curves moved into general
  position to a loose system.
* `HandleCalculus.HasLooseValue.of_isNeutralChain`.
-/

open Set Function Filter Module Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

universe u v

variable {I : Type v} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F} {c : Fin 3}
  {o : ManifoldOrientation (𝓡 2) F}

/-- Disjoint curves are carried by an isotopy to curves transverse to those of a loose system and
off its crossings. -/
theorem IsLooseSystem.exists_isotopy_general (o : ManifoldOrientation (𝓡 2) F)
    (hl : IsLooseSystem col γ) {m : ℕ} {g : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hd : Pairwise fun i j => Disjoint (g i).range (g j).range) :
    ∃ (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (g' : Fin m → SimpleClosedCurve (𝓡 2) F),
      IsCompactlyIsotopicToId (𝓡 2) φ ∧ ∀ a, (g' a).range = φ '' (g a).range ∧
        (∀ i, (g' a).IsTransverse (γ i)) ∧ Disjoint (g' a).range (crossingSet col γ) := by
  obtain ⟨φ, hφ, hgen⟩ := exists_isotopy_transverse o γ (hl.finite_crossingSet o) hd
  exact ⟨φ, fun a => (g a).mapDiffeomorph φ, hφ, fun a =>
    ⟨SimpleClosedCurve.range_mapDiffeomorph _ _, hgen a⟩⟩

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R' : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C} {z : k}

/-- An isotopy of one colour keeps the value. -/
theorem HasLooseValue.of_isotopy (hb : IsBracketInput P Q R' ΛA ΛB ΛC) (hl : IsLooseSystem col γ)
    (hl' : IsLooseSystem col γ') {φ : F → F} (hφ : IsCompactlyIsotopicToId (𝓡 2) φ)
    (hc : ∀ i, col i = c → (γ' i).range = φ '' (γ i).range)
    (hne : ∀ i, col i ≠ c → (γ' i).range = (γ i).range)
    (h : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R' ΛA ΛB ΛC o col γ' z := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, _, N, pt', hN, -⟩ := hl'.exists_isMarkingOf o fun _ => 0
  exact ⟨Y, inferInstance, N, pt', hN, Marking.Related.value_eq P Q R' ΛA ΛB ΛC hb.isTriplet
    hb.involutoryA hb.involutoryB hb.involutoryC hb.cotraceA hb.cotraceB hb.cotraceC
    (hM.related_of_isotopy hl hl' hφ hc hne hN)⟩

/-- The value survives neutral steps of the cut system of one colour, of which no intermediate
system need be transverse to the other colours. -/
theorem HasLooseValue.of_isNeutralChain [CompactSpace F] [ConnectedSpace F] {g : ℕ}
    (hb : IsBracketInput P Q R' ΛA ΛB ΛC) (hf : colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    {x y : CutVertex g F} (h : x.IsNeutralChain y) (e : Fin g ≃ {i // col i = c})
    (hl : IsLooseSystem col γ) (hl' : IsLooseSystem col γ')
    (hx : ∀ a, (γ (e a)).range = (x.curve a).range)
    (hy : ∀ a, (γ' (e a)).range = (y.curve a).range)
    (hne : ∀ i, col i ≠ c → (γ' i).range = (γ i).range)
    (hz : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R' ΛA ΛB ΛC o col γ' z := by
  classical
  suffices key : ∀ {γ' : I → SimpleClosedCurve (𝓡 2) F} {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F},
      IsLooseSystem col γ' → IsCompactlyIsotopicToId (𝓡 2) φ →
      (∀ i, col i ≠ c → (γ' i).range = (γ i).range) →
      (∀ a, (γ' (e a)).range = φ '' (y.curve a).range) →
      HasLooseValue P Q R' ΛA ΛB ΛC o col γ' z from
    key (φ := Diffeomorph.refl _ F ∞) hl' (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
      hne fun a => (hy a).trans (image_id _).symm
  clear hy hne hl'
  induction h with
  | refl =>
    intro γ' φ hl' hφ hne hφy
    refine hz.of_isotopy hb hl hl' hφ (fun i hi => ?_) hne
    obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
    obtain rfl : (e a).1 = i := congrArg Subtype.val ha
    rw [hφy, hx]
  | @tail u w _ hstep ih =>
    intro γ' φ hl' hφ hne hφw
    -- a permutation of the colour
    have hperm : ∀ σ : Equiv.Perm (Fin g), ∃ π : Equiv.Perm I, (∀ a, π (e a) = e (σ a)) ∧
        (∀ i, col i ≠ c → π i = i) ∧ ∀ i, col (π i) = col i := fun σ => by
      let f : Equiv.Perm {i // col i = c} := (e.symm.trans σ).trans e
      refine ⟨Equiv.Perm.ofSubtype f, fun a => ?_,
        fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem f hi, fun i => ?_⟩
      · rw [Equiv.Perm.ofSubtype_apply_of_mem f (e a).2]
        simp [f]
      · by_cases hi : col i = c
        · rw [Equiv.Perm.ofSubtype_apply_of_mem f hi]
          exact (f ⟨i, hi⟩).2.trans hi.symm
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem f hi]
    rcases hstep with ⟨h, σ, hh, himg⟩ | ⟨a₀, σ, hd, hkeep⟩
    · obtain ⟨π, hπ, hπne, hπc⟩ := hperm σ
      obtain ⟨ψ, hψ⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
      refine (ih (γ' := γ' ∘ π) (φ := ψ.trans φ) (hl'.comp π.injective hπc fun _ => rfl)
        (hφ.isIsotopicToIdIn_univ.comp (hψ ▸ hh.isIsotopicToIdIn_univ)).isCompactlyIsotopicToId
        (fun i hi => by rw [comp_apply, hπne i hi, hne i hi]) fun a => ?_).comp_equiv π hπc
          fun _ => rfl
      rw [comp_apply, hπ, hφw, ← himg, ← hψ, image_image]
      rfl
    · -- both systems and their union in general position
      have hdisj : Pairwise fun i j : Fin (g + 1) => Disjoint
          ((Fin.snoc u.curve (w.curve (σ a₀)) : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) i).range
          ((Fin.snoc u.curve (w.curve (σ a₀)) : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F)
            j).range := by
        have huw : ∀ a, Disjoint (u.curve a).range (w.curve (σ a₀)).range := fun a => by
          rcases eq_or_ne a a₀ with rfl | ha
          exacts [hd, hkeep a ha ▸ w.isCutSystem.1 (σ.injective.ne ha)]
        intro i j hij
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp at hij ⊢
        exacts [(huw _).symm, huw _, u.isCutSystem.1 hij]
      obtain ⟨ψ, g', hψ, hg'⟩ := hl.exists_isotopy_general o hdisj
      obtain ⟨π, hπ, hπne, hπc⟩ := hperm σ
      -- the others with curves of the colour
      obtain ⟨fill, hfill, hfillne⟩ :
          ∃ fill : (Fin g → SimpleClosedCurve (𝓡 2) F) → I → SimpleClosedCurve (𝓡 2) F,
            (∀ d a, fill d (e a) = d a) ∧ ∀ d i, col i ≠ c → fill d i = γ i :=
        ⟨fun d i => if h : col i = c then d (e.symm ⟨i, h⟩) else γ i,
          fun d a => by simp [(e a).2], fun d i hi => dif_neg hi⟩
      have hmem : ∀ {i}, col i = c → ∃ a, (e a).1 = i := fun {i} hi =>
        ⟨e.symm ⟨i, hi⟩, by simp⟩
      let gx : Fin g → SimpleClosedCurve (𝓡 2) F := fun a => g' a.castSucc
      let gy : Fin g → SimpleClosedCurve (𝓡 2) F := update gx a₀ (g' (Fin.last g))
      let idx : Fin g → Fin (g + 1) := update Fin.castSucc a₀ (Fin.last g)
      have hgy : ∀ a, gy a = g' (idx a) := fun a => by
        rcases eq_or_ne a a₀ with rfl | ha <;> simp [gy, idx, gx, *]
      have hg'd : ∀ i j, i ≠ j → Disjoint (g' i).range (g' j).range := fun i j hij => by
        rw [(hg' i).1, (hg' j).1]
        exact disjoint_image_of_injective ψ.injective (hdisj hij)
      have hloose : ∀ (ρ : Fin g → Fin (g + 1)), Injective ρ →
          IsLooseSystem col (fill fun a => g' (ρ a)) := fun ρ hρ => by
        refine hl.of_colour (c := c) (hfillne fun a => g' (ρ a)) (fun i j hi hj hij => ?_)
          (fun i j hi _ => ?_)
          fun i hi => ?_
        · obtain ⟨a, rfl⟩ := hmem hi
          obtain ⟨b, rfl⟩ := hmem hj
          rw [hfill, hfill]
          exact hg'd _ _ (hρ.ne fun h => hij (h ▸ rfl))
        · obtain ⟨a, rfl⟩ := hmem hi
          rw [hfill]
          exact (hg' _).2.1 j
        · obtain ⟨a, rfl⟩ := hmem hi
          rw [hfill]
          exact ((hg' _).2.2).mono_right (fun p ⟨q, r, _, _, hqr, hq, hr⟩ => ⟨q, r, hqr, hq, hr⟩ :
            otherCorners col γ _ ⊆ crossingSet col γ)
      have hidx₀ : idx a₀ = Fin.last g := update_self _ _ _
      have hidxa : ∀ a, a ≠ a₀ → idx a = a.castSucc := fun a ha => update_of_ne ha _ _
      have hinj : Injective idx := fun a b hab => by
        by_cases ha : a = a₀ <;> by_cases hb' : b = a₀
        · rw [ha, hb']
        · rw [ha, hidx₀, hidxa b hb'] at hab
          exact absurd hab.symm (Fin.castSucc_lt_last b).ne
        · rw [hb', hidx₀, hidxa a ha] at hab
          exact absurd hab (Fin.castSucc_lt_last a).ne
        · rw [hidxa a ha, hidxa b hb'] at hab
          exact Fin.castSucc_injective g hab
      have hlx : IsLooseSystem col (fill gx) := hloose _ (Fin.castSucc_injective g)
      have hly : IsLooseSystem col (fill gy) := funext hgy ▸ hloose _ hinj
      have hopt : ∀ (ρ : Fin g → Fin (g + 1)) (n : Fin (g + 1)), Injective ρ → (∀ a, ρ a ≠ n) →
          IsLooseSystem (fun i : Option I => i.elim c col)
            (fun i => i.elim (g' n) (fill fun a => g' (ρ a))) := fun ρ n hρ hn => by
        refine (hloose ρ hρ).option (fun i hi => ?_) (fun i hi => ?_)
          fun i i' hi hi' hii z hz hzi => ?_
        · obtain ⟨a, rfl⟩ := hmem hi
          rw [hfill]
          exact hg'd _ _ (hn a)
        · rw [hfillne _ i hi]
          exact (hg' n).2.1 i
        · rw [hfillne _ i' hi']
          rw [hfillne _ i hi] at hzi
          exact fun hzi' => disjoint_left.1 (hg' n).2.2 hz ⟨i, i', hii, hzi, hzi'⟩
      have hidxne : ∀ a, idx a ≠ a₀.castSucc := fun a => by
        by_cases ha : a = a₀
        · rw [ha, hidx₀]
          exact (Fin.castSucc_lt_last a₀).ne'
        · rw [hidxa a ha]
          exact (Fin.castSucc_injective g).ne ha
      have hlxT := hopt Fin.castSucc (Fin.last g) (Fin.castSucc_injective g)
        fun a => (Fin.castSucc_lt_last a).ne
      have hlyT : IsLooseSystem (fun i : Option I => i.elim c col)
          (fun i => i.elim (g' a₀.castSucc) (fill gy)) :=
        funext hgy ▸ hopt idx a₀.castSucc hinj hidxne
      -- the first system has the value
      have hzx : HasLooseValue P Q R' ΛA ΛB ΛC o col (fill gx) z :=
        ih hlx hψ (fun i hi => by rw [hfillne _ i hi]) fun a => by
          rw [hfill, (hg' _).1, Fin.snoc_castSucc]
      obtain ⟨z', hzy⟩ := hly.exists_hasLooseValue P Q R' ΛA ΛB ΛC o
      have h₁ := hzx.snoc_cutVertex hb hlx hlxT (u.map ψ) (fun a => (e a).2)
        (fun i hi => hmem hi) fun a => by
          rw [CutVertex.range_map_curve, hfill, (hg' _).1, Fin.snoc_castSucc]
      have hgyr : ∀ a, (gy a).range = ψ '' (w.curve (σ a)).range := fun a => by
        rw [hgy, (hg' _).1]
        rcases eq_or_ne a a₀ with rfl | ha
        · simp [idx]
        · simp [idx, ha, hkeep a ha]
      have h₂ := hzy.snoc_cutVertex hb hly hlyT (w.map ψ) (ι := fun b => (e (σ.symm b)).1)
        (fun b => (e _).2) (fun i hi => by
          obtain ⟨a, rfl⟩ := hmem hi
          exact ⟨σ a, by simp⟩) fun b => by
          rw [CutVertex.range_map_curve, hfill, hgyr, Equiv.apply_symm_apply]
      -- they make one system
      let τ : Option I ≃ Option I := Equiv.swap none (some (e a₀))
      have hτc : ∀ i, (τ i).elim c col = i.elim c col := fun i => by
        rcases i with _ | i
        · simp [τ, (e a₀).2]
        · rcases eq_or_ne i (e a₀) with rfl | hi
          · simp [τ, (e a₀).2]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne, hi]
      have hτγ : ∀ i, (τ i).elim (g' (Fin.last g)) (fill gx) =
          i.elim (g' a₀.castSucc) (fill gy) := fun i => by
        rcases i with _ | i
        · simp [τ, hfill, gx]
        · rcases eq_or_ne i (e a₀) with rfl | hi
          · simp [τ, hfill, gy]
          · rw [show τ (some i) = some i from Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hi]),
              Option.elim_some, Option.elim_some]
            by_cases hic : col i = c
            · obtain ⟨a, rfl⟩ := hmem hic
              rw [hfill, hfill]
              exact (update_of_ne (fun h => hi (congrArg (fun b => (e b).1) h)) _ _).symm
            · rw [hfillne _ i hic, hfillne _ i hic]
      obtain rfl : z' = z := mul_left_cancel₀ hf
        ((h₂.comp_equiv τ hτc hτγ).unique hb hlxT h₁)
      -- it is carried to the given system
      obtain ⟨ψ', hψ', hleft, -⟩ := hψ.isIsotopicToIdIn_univ.exists_inverse
      refine (hzy.of_isotopy (γ' := γ' ∘ π) hb hly (hl'.comp π.injective hπc fun _ => rfl)
        (hφ.isIsotopicToIdIn_univ.comp hψ').isCompactlyIsotopicToId (c := c) (fun i hi => ?_)
        fun i hi => by rw [comp_apply, hπne i hi, hne i hi, hfillne _ i hi]).comp_equiv π hπc
          fun _ => rfl
      obtain ⟨a, rfl⟩ := hmem hi
      rw [comp_apply, hπ, hφw, hfill, hgyr, image_comp φ ψ', hleft.image_image]

end HandleCalculus

end
