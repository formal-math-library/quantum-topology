/-
Arrows of homotopy categories at countable stages.
-/
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.KanEdge
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Supported

/-!
# Arrows of homotopy categories at countable stages

For a simplicial space with supported levels attached to a diagram, every arrow of the homotopy
category at the whole diagram comes from a large countable stage, and an equation or a
composition relation between arrows of a stage that holds at the whole diagram holds at all
large stages.

## Main results

* `BraidedDualizability.FFTEngine.eventually_exists_map_eq`
* `BraidedDualizability.FFTEngine.eventually_map_eq`
* `BraidedDualizability.FFTEngine.eventually_isComposite`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

namespace BraidedDualizability.FFTEngine

section HoPullback

variable {A B C A' B' C' : SSet.{v}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}

instance mono_tensorHom (α : A ⟶ A') (β : B ⟶ B') [Mono α] [Mono β] : Mono (α ⊗ₘ β) where
  right_cancellation a b h := by
    ext : 1
    · rw [← cancel_mono α]
      simpa [tensorHom_fst] using congrArg (· ≫ fst A' B') h
    · rw [← cancel_mono β]
      simpa [tensorHom_snd] using congrArg (· ≫ snd A' B') h

theorem mono_hoPullback_map (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') [Mono α] [Mono β] [Mono γ] :
    Mono (hoPullback.map α β γ hf hg) where
  right_cancellation a b h := by
    apply hoPullback.hom_ext
    · rw [← cancel_mono α]
      simpa using congrArg (· ≫ hoPullback.fst f' g') h
    · rw [← cancel_mono β]
      simpa using congrArg (· ≫ hoPullback.snd f' g') h
    · rw [← cancel_mono ((ihom (Δ[1] : SSet.{v})).map γ)]
      simpa using congrArg (· ≫ hoPullback.path f' g') h

/-- A map into a homotopy fibre product lifts along a monomorphism of cospans when its
components lift. -/
theorem exists_lift_hoPullback {P : SSet.{v}} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') [Mono γ] (a : P ⟶ hoPullback f' g')
    (h₁ : ∃ x, x ≫ α = a ≫ hoPullback.fst f' g') (h₂ : ∃ y, y ≫ β = a ≫ hoPullback.snd f' g')
    (h₃ : ∃ p, p ≫ (ihom (Δ[1] : SSet.{v})).map γ = a ≫ hoPullback.path f' g') :
    ∃ a', a' ≫ hoPullback.map α β γ hf hg = a := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨p, hp⟩ := h₃
  refine ⟨hoPullback.mk x y p ?_ ?_, ?_⟩
  · rw [← cancel_mono γ, Category.assoc, Category.assoc, hf, reassoc_of% hx, ← pathSpace.map_ev,
      reassoc_of% hp, hoPullback.condition₀]
  · rw [← cancel_mono γ, Category.assoc, Category.assoc, hg, reassoc_of% hy, ← pathSpace.map_ev,
      reassoc_of% hp, hoPullback.condition₁]
  · exact hoPullback.hom_ext (by simp [hx]) (by simp [hy]) (by simp [hp])

theorem app_injective_of_mono (α : A ⟶ A') [Mono α] (j : SimplexCategoryᵒᵖ) :
    Function.Injective (α.app j) :=
  (CategoryTheory.mono_iff_injective _).1 inferInstance

end HoPullback

section Arrows

variable {Z Z' Z'' : SimplicialObject SSet.{v}} (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'')
  [∀ j, Mono (ψ.app j)]

instance mono_mapSpace_map (x y : (Z' _⦋0⦌) _⦋0⦌) : Mono (mapSpace.map ψ x y) :=
  mono_hoPullback_map _ _ _ _ _

/-- Two arrows whose images are joined by an edge that lifts along a monomorphism are equal. -/
theorem map_eq_map_of_lift {θ : Z ⟶ Z''} (hθ : φ ≫ ψ = θ) (x y : (Z _⦋0⦌) _⦋0⦌)
    (p q : (mapSpace Z x y) _⦋0⦌)
    (e : SSet.Edge ((mapSpace.map θ x y).app (op ⦋0⦌) p) ((mapSpace.map θ x y).app (op ⦋0⦌) q))
    (h₁ : ∃ a, a ≫ ψ.app (op ⦋1⦌) = SSet.yonedaEquiv.symm e.edge ≫ hoPullback.fst _ _)
    (h₃ : ∃ a, a ≫ (ihom (Δ[1] : SSet.{v})).map (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      SSet.yonedaEquiv.symm e.edge ≫ hoPullback.path _ _) :
    HoArrow.map φ ⟨x, y, SSet.π₀.mk p⟩ = HoArrow.map φ ⟨x, y, SSet.π₀.mk q⟩ := by
  subst hθ
  obtain ⟨d, hd⟩ : ∃ d, d ≫ mapSpace.map ψ _ _ = SSet.yonedaEquiv.symm e.edge :=
    exists_lift_hoPullback _ _ _ _ _ _ h₁ ⟨_, Category.comp_id _⟩ h₃
  have hd' : (mapSpace.map ψ _ _).app (op ⦋1⦌) (SSet.yonedaEquiv d) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, hd]
    exact Equiv.apply_symm_apply _ _
  have hend : ∀ (i : Fin 2) (r : (mapSpace Z x y) _⦋0⦌),
      (mapSpace Z'' _ _).δ i e.edge = (mapSpace.map (φ ≫ ψ) x y).app (op ⦋0⦌) r →
        (mapSpace Z' _ _).δ i (SSet.yonedaEquiv d) = (mapSpace.map φ x y).app (op ⦋0⦌) r := by
    intro i r hr
    apply app_injective_of_mono (mapSpace.map ψ _ _)
    refine Eq.trans ?_ ((hr.trans (congrArg (fun t => t.app (op ⦋0⦌) r)
      (mapSpace.map_comp φ ψ x y).symm)))
    rw [← hd']
    exact NatTrans.naturality_apply (mapSpace.map ψ _ _) (SimplexCategory.δ i).op _
  change (⟨_, _, SSet.mapπ₀ (mapSpace.map φ x y) (SSet.π₀.mk p)⟩ : HoArrow Z') =
    ⟨_, _, SSet.mapπ₀ (mapSpace.map φ x y) (SSet.π₀.mk q)⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow Z')) (SSet.π₀.sound
    (SSet.Edge.mk (SSet.yonedaEquiv d) (hend 1 p e.src_eq) (hend 0 q e.tgt_eq)))

end Arrows

variable {n : ℕ}

/-- The levelwise product of two simplicial-set-valued functors of diagrams. -/
noncomputable def tensorSpace (Φ Φ' : Diagram.{v} n ⥤ SSet.{v}) :
    Diagram.{v} n ⥤ SSet.{v} where
  obj X := Φ.obj X ⊗ Φ'.obj X
  map α := Φ.map α ⊗ₘ Φ'.map α
  map_id X := by simp
  map_comp α β := by simp

variable {Φ Φ' : Diagram.{v} n ⥤ SSet.{v}}

/-- The product of two supported functors is supported. -/
theorem IsSupportedSpace.tensor (h : IsSupportedSpace Φ) (h' : IsSupportedSpace Φ') :
    IsSupportedSpace (tensorSpace Φ Φ') := by
  intro P hP
  refine IsSupported.of_components (ι := Bool)
    (Ψ := fun b => cond b (homsFrom P Φ) (homsFrom P Φ'))
    (fun b => by cases b; exacts [h' P hP, h P hP])
    (fun b => match b with
      | true => { app := fun X => ↾fun a : P ⟶ Φ.obj X ⊗ Φ'.obj X => a ≫ fst _ _
                  naturality := fun X Y α => ConcreteCategory.hom_ext _ _
                    fun a : P ⟶ Φ.obj X ⊗ Φ'.obj X => (Category.assoc _ _ _).trans
                      ((congrArg (a ≫ ·) (tensorHom_fst _ _)).trans (Category.assoc _ _ _).symm) }
      | false => { app := fun X => ↾fun a : P ⟶ Φ.obj X ⊗ Φ'.obj X => a ≫ snd _ _
                   naturality := fun X Y α => ConcreteCategory.hom_ext _ _
                     fun a : P ⟶ Φ.obj X ⊗ Φ'.obj X => (Category.assoc _ _ _).trans
                      ((congrArg (a ≫ ·) (tensorHom_snd _ _)).trans (Category.assoc _ _ _).symm) })
    (fun X a b e => CartesianMonoidalCategory.hom_ext _ _ (e true) (e false)) ?_
  intro X Y α _ (a : P ⟶ Φ.obj X ⊗ Φ'.obj X) ha
  obtain ⟨(y : P ⟶ Φ.obj Y), hy⟩ := ha true
  obtain ⟨(z : P ⟶ Φ'.obj Y), hz⟩ := ha false
  refine ⟨lift y z, ?_⟩
  change lift y z ≫ (Φ.map α ⊗ₘ Φ'.map α) = a
  rw [lift_map]
  exact CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans hy)
    ((lift_snd _ _).trans hz)

/-- A supported functor sends injective maps of diagrams to monomorphisms. -/
theorem IsSupportedSpace.mono_map (h : IsSupportedSpace Φ) {X Y : Diagram.{v} n} (α : Y ⟶ X)
    (hα : IsInjective α) : Mono (Φ.map α) where
  right_cancellation {P} a b e := SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun p => by
    have he := (h (SSet.stdSimplex.obj j.unop) (countable_stdSimplex_obj _)).injective α hα
      (a₁ := SSet.yonedaEquiv.symm p ≫ a) (a₂ := SSet.yonedaEquiv.symm p ≫ b)
      (show (SSet.yonedaEquiv.symm p ≫ a) ≫ Φ.map α = (SSet.yonedaEquiv.symm p ≫ b) ≫ Φ.map α by
        rw [Category.assoc, Category.assoc, e])
    have h' := (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv he).trans (SSet.yonedaEquiv_comp _ _))
    rwa [Equiv.apply_symm_apply] at h'

variable {X : Diagram.{v} n}

/-- A map from a countable simplicial set lifts to all large stages. -/
theorem eventually_lift_hom (h : IsSupportedSpace Φ) {P : SSet.{v}}
    (hP : ∀ j, Countable (P.obj j)) (g : P ⟶ Φ.obj X) :
    ∀ᶠ T : Stage X in Filter.atTop, ∃ g', g' ≫ Φ.map T.ι = g :=
  Stage.eventually_mem_range (h P hP) g

/-- A point lifts to all large stages. -/
theorem eventually_lift_point (h : IsSupportedSpace Φ) (a : (Φ.obj X) _⦋0⦌) :
    ∀ᶠ T : Stage X in Filter.atTop, ∃ a', (Φ.map T.ι).app (op ⦋0⦌) a' = a := by
  filter_upwards [eventually_lift_hom h (countable_stdSimplex_obj _)
    (SSet.yonedaEquiv.symm a)] with T ⟨g, hg⟩
  exact ⟨SSet.yonedaEquiv g, by rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩

variable {F : Diagram.{v} n ⥤ SimplicialObject SSet.{v}}
  (hF : ∀ j, IsSupportedSpace (F ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{v}).obj j))

include hF

theorem mono_app_map_ι (T : Stage X) (j : SimplexCategoryᵒᵖ) : Mono ((F.map T.ι).app j) :=
  (hF j).mono_map _ (isInjective_subι _ _)

/-- An arrow of the homotopy category comes from all large stages. -/
theorem eventually_exists_map_eq (u : HoArrow (F.obj X)) :
    ∀ᶠ T : Stage X in Filter.atTop, ∃ v : HoArrow (F.obj T.obj), v.map (F.map T.ι) = u := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  filter_upwards [eventually_lift_point (hF (op ⦋0⦌)) x, eventually_lift_point (hF (op ⦋0⦌)) y,
    eventually_lift_hom (hF (op ⦋1⦌)) (countable_stdSimplex_obj _)
      (SSet.yonedaEquiv.symm p ≫ hoPullback.fst _ _),
    eventually_lift_hom ((hF (op ⦋0⦌)).tensor (hF (op ⦋0⦌))).paths (countable_stdSimplex_obj _)
      (SSet.yonedaEquiv.symm p ≫ hoPullback.path _ _)] with T ⟨x', hx⟩ ⟨y', hy⟩ h₁ h₃
  change ((F.map T.ι).app _).app _ x' = x at hx
  change ((F.map T.ι).app _).app _ y' = y at hy
  subst hx hy
  have := mono_app_map_ι hF T
  obtain ⟨d, hd⟩ : ∃ d, d ≫ mapSpace.map (F.map T.ι) x' y' = SSet.yonedaEquiv.symm p :=
    exists_lift_hoPullback _ _ _ _ _ _ h₁ ⟨_, Category.comp_id _⟩ h₃
  refine ⟨⟨x', y', SSet.π₀.mk (SSet.yonedaEquiv d)⟩, ?_⟩
  change (⟨_, _, SSet.mapπ₀ _ (SSet.π₀.mk (SSet.yonedaEquiv d))⟩ : HoArrow (F.obj X)) = _
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hd, Equiv.apply_symm_apply]

/-- Arrows of a stage that are equal at the whole diagram are equal at all large stages. -/
theorem eventually_map_eq (hX : ∀ j, SSet.KanComplex ((F.obj X).obj j)) {T₀ : Stage X}
    {u v : HoArrow (F.obj T₀.obj)} (h : u.map (F.map T₀.ι) = v.map (F.map T₀.ι)) :
    ∀ᶠ T : Stage X in Filter.atTop, ∀ hT : T₀ ≤ T,
      u.map (F.map (Stage.map hT)) = v.map (F.map (Stage.map hT)) := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  have := mono_app_map_ι hF T₀
  have hinj := app_injective_of_mono ((F.map T₀.ι).app (op ⦋0⦌)) (op ⦋0⦌)
  obtain ⟨e₁, h'⟩ := Sigma.mk.inj h
  obtain rfl := hinj e₁
  obtain ⟨e₂, h''⟩ := Sigma.mk.inj (eq_of_heq h')
  obtain rfl := hinj e₂
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c'
  have hpq := eq_of_heq h''
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hpq
  have := hX (op ⦋1⦌)
  have := hX (op ⦋0⦌)
  have := kanComplex_tensor ((F.obj X) _⦋0⦌) ((F.obj X) _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (mapSpace (F.obj X) (((F.map T₀.ι).app _).app _ x)
      (((F.map T₀.ι).app _).app _ y)) := kanComplex_hoPullback _ _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hpq
  filter_upwards [eventually_lift_hom (hF (op ⦋1⦌)) (countable_stdSimplex_obj _)
      (SSet.yonedaEquiv.symm e.edge ≫ hoPullback.fst _ _),
    eventually_lift_hom ((hF (op ⦋0⦌)).tensor (hF (op ⦋0⦌))).paths (countable_stdSimplex_obj _)
      (SSet.yonedaEquiv.symm e.edge ≫ hoPullback.path _ _)] with T h₁ h₃ hT
  have := mono_app_map_ι hF T
  exact map_eq_map_of_lift (F.map (Stage.map hT)) (F.map T.ι)
    (by rw [← F.map_comp]; rfl) x y p q e h₁ h₃

/-- A composition relation at the whole diagram between images of arrows of a stage holds at
all large stages. -/
theorem eventually_isComposite (hX : ∀ j, SSet.KanComplex ((F.obj X).obj j)) {T₀ : Stage X}
    {u v w : HoArrow (F.obj T₀.obj)}
    (h : HoArrow.IsComposite (u.map (F.map T₀.ι)) (v.map (F.map T₀.ι)) (w.map (F.map T₀.ι))) :
    ∀ᶠ T : Stage X in Filter.atTop, ∀ hT : T₀ ≤ T,
      HoArrow.IsComposite (u.map (F.map (Stage.map hT))) (v.map (F.map (Stage.map hT)))
        (w.map (F.map (Stage.map hT))) := by
  obtain ⟨x, y, z, u', v', w', ⟨t, rfl, rfl, rfl⟩, hu, hv, hw⟩ := h
  have hlift : ∀ᶠ T : Stage X in Filter.atTop, ∃ a b c : HoArrow (F.obj T.obj),
      HoArrow.IsComposite a b c ∧ a.map (F.map T.ι) = u.map (F.map T₀.ι) ∧
        b.map (F.map T.ι) = v.map (F.map T₀.ι) ∧ c.map (F.map T.ι) = w.map (F.map T₀.ι) := by
    rw [hu, hv, hw]
    clear hu hv hw
    filter_upwards [eventually_lift_point (hF (op ⦋0⦌)) x, eventually_lift_point (hF (op ⦋0⦌)) y,
      eventually_lift_point (hF (op ⦋0⦌)) z,
      eventually_lift_hom (hF (op ⦋2⦌)) (countable_stdSimplex_obj _)
        (SSet.yonedaEquiv.symm t ≫ hoPullback.fst _ _),
      eventually_lift_hom ((hF (op ⦋0⦌)).tensor ((hF (op ⦋0⦌)).tensor (hF (op ⦋0⦌)))).paths
        (countable_stdSimplex_obj _) (SSet.yonedaEquiv.symm t ≫ hoPullback.path _ _)]
      with T ⟨x', hx⟩ ⟨y', hy⟩ ⟨z', hz⟩ h₁ h₃
    change ((F.map T.ι).app _).app _ x' = x at hx
    change ((F.map T.ι).app _).app _ y' = y at hy
    change ((F.map T.ι).app _).app _ z' = z at hz
    subst hx hy hz
    have := mono_app_map_ι hF T
    obtain ⟨d, hd⟩ : ∃ d, d ≫ compSpace.map (F.map T.ι) x' y' z' = SSet.yonedaEquiv.symm t :=
      exists_lift_hoPullback _ _ _ _ _ _ h₁ ⟨_, Category.comp_id _⟩ h₃
    have ht : (compSpace.map (F.map T.ι) x' y' z').app (op ⦋0⦌) (SSet.yonedaEquiv d) = t := by
      rw [← SSet.yonedaEquiv_comp, hd, Equiv.apply_symm_apply]
    refine ⟨⟨x', y', _⟩, ⟨y', z', _⟩, ⟨x', z', _⟩,
      ⟨x', y', z', _, _, _, ⟨SSet.yonedaEquiv d, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    all_goals
      refine congrArg (fun c => (⟨_, _, c⟩ : HoArrow (F.obj X)))
        ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
      rw [← ht]
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (SSet.yonedaEquiv d))
        (compSpace.map_first (F.map T.ι) x' y' z')).symm
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (SSet.yonedaEquiv d))
        (compSpace.map_second (F.map T.ι) x' y' z')).symm
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (SSet.yonedaEquiv d))
        (compSpace.map_composite (F.map T.ι) x' y' z')).symm
  obtain ⟨T₁, h₀₁, a, b, c, habc, ha, hb, hc⟩ :=
    ((Filter.eventually_ge_atTop T₀).and hlift).exists
  have himg : ∀ q : HoArrow (F.obj T₀.obj),
      (q.map (F.map (Stage.map h₀₁))).map (F.map T₁.ι) = q.map (F.map T₀.ι) := fun q => by
    rw [HoArrow.map_map, ← F.map_comp]
    rfl
  filter_upwards [Filter.eventually_ge_atTop T₁,
    eventually_map_eq hF hX (ha.trans (himg u).symm),
    eventually_map_eq hF hX (hb.trans (himg v).symm),
    eventually_map_eq hF hX (hc.trans (himg w).symm)] with T h₁ eu ev ew hT
  have := habc.map (F.map (Stage.map h₁))
  rw [eu h₁, ev h₁, ew h₁, HoArrow.map_map, HoArrow.map_map, HoArrow.map_map, ← F.map_comp]
    at this
  exact this

end BraidedDualizability.FFTEngine
