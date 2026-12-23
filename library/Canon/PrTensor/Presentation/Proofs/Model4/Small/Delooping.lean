import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoPullback

/-!
# Homotopical smallness from path spaces

A Kan complex with a small set of path components and homotopically small spaces of paths is
homotopically small: a filler of the boundary of a simplex is deformed onto one with constant
boundary, whose lift to the contractible space of paths into a point has as boundary a map to the
space of loops, and the homotopy class of that map determines the filler up to homotopy relative
to the boundary.

## Main results

* `BraidedDualizability.BrTensModel.Small.isHoSmall_of_paths`
-/

universe w v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra HigherCat SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Small

variable {X K : SSet.{v}}

/-- In a Kan complex whose identity is homotopic to a map through a point, two maps with the same
restriction are homotopic relative to it. -/
theorem relHomotopic_of_contractible [SSet.KanComplex X] (r : X ⟶ (Δ[0] : SSet.{v}))
    (c : (Δ[0] : SSet.{v}) ⟶ X) (h : HomotopyClass.mk (r ≫ c) = HomotopyClass.mk (𝟙 X))
    {A L : SSet.{v}} (j : A ⟶ L) [Mono j] {f g : L ⟶ X} (hfg : j ≫ f = j ≫ g) :
    RelHomotopic j f g := by
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h.symm
  have e : SSet.ι₁ ≫ f ▷ Δ[1] ≫ H.h = SSet.ι₁ ≫ g ▷ Δ[1] ≫ H.h := by
    simp only [SSet.ι₁_comp_assoc, H.h₁]
    rw [← Category.assoc f, ← Category.assoc g, SSet.stdSimplex.isTerminalObj₀.hom_ext (f ≫ r)
      (g ≫ r)]
  have key := RelHomotopic.of_transported (j := j) (G := f ▷ Δ[1] ≫ H.h) (G' := g ▷ Δ[1] ≫ H.h)
    (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hfg])
    (by rw [e]; exact RelHomotopic.refl j _)
  simpa [SSet.ι₀_comp_assoc] using key

/-- A Kan complex with a small set of path components and homotopically small spaces of paths is
homotopically small. -/
theorem isHoSmall_of_paths [SSet.KanComplex K] (h₀ : _root_.Small.{w} (SSet.π₀ K))
    (hP : ∀ a b : K _⦋0⦌,
      IsHoSmall.{w} (hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K))) :
    IsHoSmall.{w} K := by
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  refine isHoSmall_iff.2 fun n b => ?_
  let last : (Δ[n] : SSet.{v}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)
  let pt : (Δ[n] : SSet.{v}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[n]
  let j : (∂Δ[n] : SSet.{v}) ⟶ Δ[n] := ∂Δ[n].ι
  -- one filler over each path component of last vertices
  let C := {c : SSet.π₀ K // ∃ e : Δ[n] ⟶ K, j ≫ e = b ∧ SSet.π₀.mk (e.app _ last) = c}
  let e₀ : C → (Δ[n] ⟶ K) := fun c => c.2.choose
  let x : C → K _⦋0⦌ := fun c => (e₀ c).app _ last
  let Hb : C → ((∂Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ K) := fun c =>
    j ▷ Δ[1] ≫ simplexContraction n ≫ e₀ c
  have hend : ∀ e : Δ[n] ⟶ K, SSet.ι₁ ≫ simplexContraction n ≫ e =
      pt ≫ SSet.const (e.app _ last) := by
    intro e
    rw [← Category.assoc, ι₁_simplexContraction, SSet.comp_const, SSet.const_comp]
  have hHb₀ : ∀ c, SSet.ι₀ ≫ Hb c = b := by
    intro c
    rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, ι₀_simplexContraction, Category.id_comp]
    exact c.2.choose_spec.1
  have hHb₁ : ∀ c, SSet.ι₁ ≫ Hb c = j ≫ pt ≫ SSet.const (x c) := by
    intro c
    rw [SSet.ι₁_comp_assoc, hend]
  -- small models of the loop spaces
  let cx : C → ((Δ[0] : SSet.{v}) ⟶ K) := fun c => SSet.const (x c)
  have kΩ : ∀ c, SSet.KanComplex (hoPullback (cx c) (cx c)) := fun c => kanComplex_hoPullback _ _
  choose E hE _ hEK hEι using fun c => exists_smallModel (hP (x c) (x c)) (fun _ => ∅) fun _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  choose gE hιg hgι using fun c => (hEι c).exists_homotopyInverse
  have : ∀ c, _root_.Small.{w} ((∂Δ[n] : SSet.{v}) ⟶ (E c : SSet.{v})) := fun c => by
    have : ∀ m, _root_.Small.{w} ((E c).obj m) := hE c
    exact small_of_injective (β := ∀ m, (∂Δ[n] : SSet.{v}).obj m → (E c).obj m)
      (f := fun p m y => p.app m y) fun p p' h => by
        ext m y
        exact congrFun (congrFun h m) y
  refine exists_small_representatives (S := Σ c : C, ((∂Δ[n] : SSet.{v}) ⟶ (E c : SSet.{v})))
    (fun e s => ∃ (G : Δ[n] ⊗ Δ[1] ⟶ K) (γ : Δ[n] ⟶ hoPullback (𝟙 K) (cx s.1))
      (ℓ : (∂Δ[n] : SSet.{v}) ⟶ hoPullback (cx s.1) (cx s.1)),
      j ▷ Δ[1] ≫ G = Hb s.1 ∧ SSet.ι₀ ≫ G = e ∧
        γ ≫ hoPullback.fst (𝟙 K) (cx s.1) = SSet.ι₁ ≫ G ∧
        ℓ ≫ hoPullback.path _ _ = j ≫ γ ≫ hoPullback.path _ _ ∧ ℓ ≫ gE s.1 = s.2) ?_ ?_
  · intro e he
    let c : C := ⟨SSet.π₀.mk (e.app _ last), e, he, rfl⟩
    have hx : SSet.π₀.mk (x c) = SSet.π₀.mk (e.app _ last) := c.2.choose_spec.2
    obtain ⟨G, -, hG, hG₀⟩ := exists_lift_cylinder_of_mono j
      (p := terminal.from K) (terminal.from _) (Hb c) 0 e (terminal.hom_ext _ _)
      (terminal.hom_ext _ _) (he.trans (hHb₀ c).symm)
    change SSet.ι₀ ≫ G = e at hG₀
    let f := SSet.ι₁ ≫ G
    have hf : SSet.π₀.mk (f.app _ last) = SSet.π₀.mk (x c) := by
      let φ : K ⟶ discrete.obj (SSet.π₀ K) := discreteHomEquiv.symm id
      have hφ : ∀ y, φ.app _ y = SSet.π₀.mk y := fun y =>
        congrFun (discreteHomEquiv.apply_symm_apply id) (SSet.π₀.mk y)
      have h := eq_of_homotopyClass_mk_eq_discrete (HomotopyClass.mk_comp_congr_left
        (HomotopyClass.mk_eq_of_homotopy (f := e) (g := f)
          { h := G, h₀ := hG₀, h₁ := rfl, rel := by ext _ ⟨⟨_, hy⟩, _⟩; simp at hy }) φ)
      have h' := congrArg (fun t => t.app _ last) h
      rw [hx, ← hφ, ← hφ]
      exact h'.symm
    -- a point of the paths into `x c` over the last vertex of `f`
    obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq K hf
    let a : (Δ[0] : SSet.{v}) ⟶ K := SSet.const (f.app _ last)
    obtain ⟨R, hR₀, hR₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (f.app _ last) (x c)).2 ⟨ed⟩
    let q : (Δ[0] : SSet.{v}) ⟶ hoPullback (𝟙 K) (cx c) :=
      hoPullback.mk a (𝟙 _) R (by rw [Category.comp_id, hR₀]) (by rw [Category.id_comp, hR₁])
    have := fibration_hoPullback_fst (𝟙 K) (cx c)
    obtain ⟨G', hG', -, hG₁'⟩ := exists_lift_cylinder_of_mono
      (⊥ : (Δ[n] : SSet.{v}).Subcomplex).ι (p := hoPullback.fst (𝟙 K) (cx c))
      (simplexContraction n ≫ f) (fst _ _ ≫ SSet.Subcomplex.isInitialBot.to _) 1 (pt ≫ q)
      (by ext m ⟨⟨_, hy⟩, _⟩; simp at hy)
      (by rw [Category.assoc, hoPullback.mk_fst]; exact (hend f).symm)
      (by ext m ⟨_, hy⟩; simp at hy)
    let γ := SSet.ι₀ ≫ G'
    have hγ : γ ≫ hoPullback.fst (𝟙 K) (cx c) = f := by
      rw [Category.assoc, hG', ← Category.assoc, ι₀_simplexContraction, Category.id_comp]
    have hjf : j ≫ f = j ≫ pt ≫ cx c := by
      rw [← SSet.ι₁_comp_assoc, hG]
      exact hHb₁ c
    let ℓ : (∂Δ[n] : SSet.{v}) ⟶ hoPullback (cx c) (cx c) :=
      hoPullback.mk (j ≫ pt) (j ≫ pt) (j ≫ γ ≫ hoPullback.path _ _)
        (by
            rw [Category.assoc, ← hjf, ← hγ, Category.assoc, Category.assoc, Category.assoc,
          ← hoPullback.condition₀, Category.comp_id]
            rfl)
        (by rw [Category.assoc, Category.assoc, Category.assoc, ← hoPullback.condition₁,
          ← Category.assoc γ, SSet.stdSimplex.isTerminalObj₀.hom_ext (γ ≫ hoPullback.snd _ _) pt])
    exact ⟨⟨c, ℓ ≫ gE c⟩, G, γ, ℓ, hG, hG₀, hγ, hoPullback.mk_path _ _ _ _ _, rfl⟩
  · rintro e e' - - ⟨c, s⟩ ⟨G, γ, ℓ, hG, hG₀, hγ, hℓ, hs⟩ ⟨G', γ', ℓ', hG', hG₀', hγ', hℓ', hs'⟩
    dsimp only at *
    let ω : hoPullback (cx c) (cx c) ⟶ hoPullback (𝟙 K) (cx c) :=
      hoPullback.mk (hoPullback.fst _ _ ≫ cx c) (hoPullback.snd _ _) (hoPullback.path _ _)
        (by rw [Category.comp_id, hoPullback.condition₀]) (hoPullback.condition₁ _ _)
    have hω : ∀ {γ₀ : Δ[n] ⟶ hoPullback (𝟙 K) (cx c)} {G₀ : Δ[n] ⊗ Δ[1] ⟶ K}
        {ℓ₀ : (∂Δ[n] : SSet.{v}) ⟶ hoPullback (cx c) (cx c)}, j ▷ Δ[1] ≫ G₀ = Hb c →
        γ₀ ≫ hoPullback.fst (𝟙 K) (cx c) = SSet.ι₁ ≫ G₀ →
        ℓ₀ ≫ hoPullback.path _ _ = j ≫ γ₀ ≫ hoPullback.path _ _ → ℓ₀ ≫ ω = j ≫ γ₀ := by
      intro γ₀ G₀ ℓ₀ h h' h''
      refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · rw [Category.assoc, hoPullback.mk_fst, Category.assoc, h', ← SSet.ι₁_comp_assoc, h,
          hHb₁, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ cx c) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [Category.assoc, hoPullback.mk_path, Category.assoc]
        exact h''
    have hℓω := hω hG hγ hℓ
    have hℓω' := hω hG' hγ' hℓ'
    have hℓℓ : HomotopyClass.mk ℓ = HomotopyClass.mk ℓ' := by
      have hid : ∀ l : (∂Δ[n] : SSet.{v}) ⟶ hoPullback (cx c) (cx c),
          HomotopyClass.mk (l ≫ gE c ≫ (E c).ι) = HomotopyClass.mk l := fun l => by
        have h := HomotopyClass.mk_comp_congr_right l (hgι c)
        rwa [Category.comp_id] at h
      rw [← hid ℓ, ← hid ℓ', reassoc_of% hs, reassoc_of% hs']
    obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hℓℓ
    have : SSet.KanComplex (hoPullback (𝟙 K) (cx c)) := kanComplex_hoPullback _ _
    obtain ⟨M, -, hM, hM₀⟩ := exists_lift_cylinder_of_mono j
      (p := terminal.from (hoPullback (𝟙 K) (cx c))) (terminal.from _) (H.h ≫ ω) 0 γ
      (terminal.hom_ext _ _) (terminal.hom_ext _ _) (by
        show j ≫ γ = SSet.ι₀ ≫ H.h ≫ ω
        rw [reassoc_of% H.h₀, hℓω])
    change SSet.ι₀ ≫ M = γ at hM₀
    have h₁ : RelHomotopic j (SSet.ι₁ ≫ G) ((SSet.ι₁ ≫ M) ≫ hoPullback.fst (𝟙 K) (cx c)) := by
      refine ⟨M ≫ hoPullback.fst _ _, by rw [reassoc_of% hM₀, hγ], (Category.assoc _ _ _).symm,
        ?_⟩
      rw [reassoc_of% hM, hoPullback.mk_fst, ← hγ, ← reassoc_of% hℓω, hoPullback.mk_fst]
      simp only [← Category.assoc]
      exact congrArg (· ≫ cx c) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hc : HomotopyClass.mk (hoPullback.snd (𝟙 K) (cx c) ≫
        hoPullback.lift (a := cx c) (b := 𝟙 _) (f := 𝟙 K) (g := cx c) (by simp)) =
        HomotopyClass.mk (𝟙 _) := by
      obtain ⟨r, -, hr⟩ :=
        (isWeakEquivalence_hoPullback_lift_id_left (cx c)).exists_homotopyInverse
      rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (hoPullback.snd (𝟙 K) (cx c)) r]
    have h₂ := (relHomotopic_of_contractible _ _ hc j (f := SSet.ι₁ ≫ M) (g := γ') (by
      rw [← SSet.ι₁_comp_assoc, hM, reassoc_of% H.h₁, hℓω'])).postcomp
        (hoPullback.fst (𝟙 K) (cx c))
    rw [hγ'] at h₂
    have h := RelHomotopic.of_transported (hG.trans hG'.symm) (h₁.trans h₂)
    rw [hG₀, hG₀'] at h
    exact h

end BraidedDualizability.BrTensModel.Small
