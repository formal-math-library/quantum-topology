/-
Handle slides keep the contraction of a datum.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Trisection.Proofs.Loose.Diagram
import Canon.Trisection.Proofs.Loose.SlideNeutral
import Canon.Trisection.Proofs.Move.Colour

/-!
# Handle slides

A handle slide replaces one curve of a colour by one that misses it, so the maximal cut systems of
the colour before and after it are joined by one neutral step.

## Main results

* `HandleCalculus.exists_equiv_eq_of_iUnion_eq`: two families of disjoint closed connected sets
  with one union have the same members.
* `HandleCalculus.contraction_eq_of_isHandleSlide`.
-/

open Set Metric Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Two finite families of pairwise disjoint closed connected sets with the same union have the
same members. -/
theorem exists_equiv_eq_of_iUnion_eq {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    {A : ι → Set X} {B : κ → Set X} (hA : ∀ i, IsClosed (A i) ∧ IsConnected (A i))
    (hB : ∀ j, IsClosed (B j) ∧ IsConnected (B j)) (hdA : Pairwise (Disjoint on A))
    (hdB : Pairwise (Disjoint on B)) (h : ⋃ i, A i = ⋃ j, B j) :
    ∃ σ : ι ≃ κ, ∀ i, B (σ i) = A i := by
  choose σ hσ using fun i => DiagramMoves.exists_subset_of_subset_iUnion (fun j => (hB j).1) hdB
    (hA i).2 (h ▸ subset_iUnion A i)
  choose τ hτ using fun j => DiagramMoves.exists_subset_of_subset_iUnion (fun i => (hA i).1) hdA
    (hB j).2 (h.symm ▸ subset_iUnion B j)
  have hl : ∀ i, τ (σ i) = i := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hA i).2.nonempty
    exact disjoint_left.1 (hdA hne) (hτ _ (hσ i hx)) hx
  have hr : ∀ j, σ (τ j) = j := fun j => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hB j).2.nonempty
    exact disjoint_left.1 (hdB hne) (hσ _ (hτ j hx)) hx
  refine ⟨⟨σ, τ, hl, hr⟩, fun i => Subset.antisymm ?_ (hσ i)⟩
  simpa [hl i] using hτ (σ i)

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- A diagram and a diagram with a handle slid have one contraction. -/
theorem contraction_eq_of_isHandleSlide (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    {T T' : Trisection.Diagram} (h : Trisection.IsHandleSlide T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    D.stateSum P Q R ΛA ΛB ΛC = D'.stateSum P Q R ΛA ΛB ΛC := by
  have hg := DiagramMoves.genus_eq_of_isHandleSlide h
  obtain ⟨⟨S', g', hg', k', curve', he', hn', hd', hT'⟩, htr', h3'⟩ := T'
  obtain ⟨hS, c, i, j, Pm, hij, hother, hlocal, hinj, hi, hj, hdisj, hnew⟩ := h
  dsimp only at hS hg
  subst hS
  subst hg
  set T' : Trisection.Diagram :=
    ⟨⟨T.surface, T.genus, hg', k', curve', he', hn', hd', hT'⟩, htr', h3'⟩
  have := compactSpace_diagramSurface T
  have := DiagramModels.connectedSpace_surface T
  obtain ⟨x, hx⟩ := exists_cutVertex_colour T c
  obtain ⟨y, hy⟩ := exists_cutVertex_colour T' c
  obtain ⟨h0, h1, h3⟩ := DiagramMoves.sphere_subset_discWithHoles_two
  -- the curves of the colour after the slide
  have hband : IsClosed (Pm '' sphere 0 3) ∧ IsConnected (Pm '' sphere (0 : ℂ) 3) := by
    have hc : ContinuousOn Pm (sphere 0 3) := fun z hz =>
      (hlocal.contMDiffOn z (h3 hz)).continuousWithinAt.mono h3
    exact ⟨((isCompact_sphere _ _).image_of_continuousOn hc).isClosed,
      (isConnected_sphere (by simp [Complex.rank_real_complex]) _ (by norm_num)).image _ hc⟩
  have hne : ∀ w : ℂ, ∀ r : ℝ, ‖w‖ + r < 3 → Disjoint (sphere (0 : ℂ) 3) (sphere w r) :=
    fun w r hwr => disjoint_left.2 fun z hz hz' => by
      rw [mem_sphere_iff_norm] at hz hz'
      rw [sub_zero] at hz
      have := norm_sub_norm_le z w
      linarith
  have himg : ∀ {s t : Set ℂ}, Disjoint s t → s ⊆ Manifold3.discWithHoles 2 →
      t ⊆ Manifold3.discWithHoles 2 → Disjoint (Pm '' s) (Pm '' t) := fun {s t} hst hs ht => by
    rw [disjoint_left]
    rintro - ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact disjoint_left.1 hst hz (hinj (ht hw) (hs hz) e ▸ hw)
  have hband' : ∀ l, Disjoint (Pm '' sphere (0 : ℂ) 3) (range (T.curve c l)) := fun l => by
    by_cases hli : l = i
    · rw [hli, ← hi]
      exact himg (hne 0 _ (by norm_num)) h3 h0
    by_cases hlj : l = j
    · rw [hlj, ← hj]
      exact himg (hne 1 _ (by norm_num)) h3 h1
    · exact (hdisj l hli hlj).mono_left (image_mono h3)
  let new : Fin T.genus → Set T.surface.carrier :=
    update (fun l => range (T.curve c l)) i (Pm '' sphere 0 3)
  have hnewA : ∀ l, IsClosed (new l) ∧ IsConnected (new l) := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simpa [new] using hband
    · simpa [new, hl] using DiagramMoves.isClosed_isConnected_curve T c l
  have hnewd : Pairwise (Disjoint on new) := fun a b hab => by
    simp only [onFun, new, update_apply]
    split_ifs with ha hb' hb'
    exacts [absurd (ha.trans hb'.symm) hab, hband' b, (hband' a).symm,
      T.disjoint c hab]
  have hsys : ⋃ l, new l = ⋃ l, range (T'.curve c l) := by
    refine Eq.trans ?_ hnew.symm
    ext p
    simp only [new, mem_iUnion, mem_union, update_apply]
    constructor
    · rintro ⟨l, hl⟩
      split_ifs at hl with hli
      exacts [.inr hl, .inl ⟨l, hli, hl⟩]
    · rintro (⟨l, hli, hl⟩ | hp)
      exacts [⟨l, by rw [if_neg hli]; exact hl⟩, ⟨i, by rw [if_pos rfl]; exact hp⟩]
  obtain ⟨σ, hσ⟩ := exists_equiv_eq_of_iUnion_eq hnewA
    (DiagramMoves.isClosed_isConnected_curve T' c) hnewd
    (T'.disjoint c) hsys
  have hxr : ∀ a, (x.curve a).range = range (T.curve c a) := fun a => by
    rw [hx, Standard.colourCurve, SimpleClosedCurve.range_ofCircle]
  have hyr : ∀ a, (y.curve a).range = range (T'.curve c a) := fun a => by
    rw [hy, Standard.colourCurve, SimpleClosedCurve.range_ofCircle]
  have hstep : x.IsNeutralStep y := by
    refine .inr ⟨i, σ, ?_, fun a ha => ?_⟩
    · rw [hxr, hyr, hσ]
      simpa [new] using (hband' i).symm
    · rw [hxr, hyr, hσ]
      simp [new, ha]
  -- the other colours, renumbered
  have hperm : ∀ c', ∃ π : Equiv.Perm (Fin T.genus), (c' = c → π = Equiv.refl _) ∧
      (c' ≠ c → ∀ a, range (T'.curve c' (π a)) = range (T.curve c' a)) := fun c' => by
    by_cases hc' : c' = c
    · exact ⟨Equiv.refl _, fun _ => rfl, fun h => absurd hc' h⟩
    · obtain ⟨π, hπ⟩ := exists_equiv_eq_of_iUnion_eq (DiagramMoves.isClosed_isConnected_curve T c')
        (DiagramMoves.isClosed_isConnected_curve T' c') (T.disjoint c')
        (T'.disjoint c')
        (hother c' hc').symm
      exact ⟨π, fun h => absurd h hc', fun _ => hπ⟩
  choose π hπc hπ using hperm
  let δ : (Σ _ : Fin 3, Fin T.genus) → SimpleClosedCurve (𝓡 2) T.surface.carrier :=
    diagramCurve T' ∘ Equiv.sigmaCongrRight π
  have hδ : IsLooseSystem Sigma.fst δ := (isLooseSystem_diagramCurve T').comp
    (Equiv.sigmaCongrRight π).injective (fun _ => rfl) fun _ => rfl
  have hz : HasLooseValue P Q R ΛA ΛB ΛC T.surface.orientation.toOther Sigma.fst δ
      (D.stateSum P Q R ΛA ΛB ΛC) := by
    refine (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC).of_isNeutralChain hb (hf c)
      (Relation.ReflTransGen.single hstep)
      (Equiv.sigmaSubtype (β := fun _ : Fin 3 => Fin T.genus) c).symm
      (isLooseSystem_diagramCurve T) hδ (fun a => ?_) (fun a => ?_) ?_
    · rw [hxr, range_diagramCurve]
      rfl
    · rw [hyr]
      show (diagramCurve T' ⟨c, π c a⟩).range = _
      rw [range_diagramCurve, hπc c rfl]
      rfl
    · rintro ⟨c', a⟩ hc'
      show (diagramCurve T' ⟨c', π c' a⟩).range = _
      rw [range_diagramCurve, range_diagramCurve]
      exact hπ c' hc' a
  exact HasLooseValue.unique hb (isLooseSystem_diagramCurve T')
    (hz.comp_equiv (Equiv.sigmaCongrRight π) (fun _ => rfl) fun _ => rfl)
    (hasLooseValue_diagramCurve hD' P Q R ΛA ΛB ΛC)

end HandleCalculus

end
