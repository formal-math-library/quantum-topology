import Canon.Other.Proofs.LinkHomology.BarNatan.Cobordism

/-!
# Cobordisms side by side

A cobordism from a finite set of circles to the empty smoothing may be placed beside a cobordism
of smoothings with ends. Placed beside a product cobordism it fills in a finite set of circles,
which is how a local picture is glued into a punctured cobordism.
-/

namespace Canon.BarNatan

open ComponentData Sum

variable {n m : ℕ}

/-- The map of boundary labels given by maps of the circles and of the ends. -/
def atomMap {S' T' : Smoothing m} {S T : Smoothing n} (α : S'.Circle → S.Circle)
    (β : T'.Circle → T.Circle) (γ : Fin m → Fin n) : Atom S' T' → Atom S T :=
  Sum.map α (Sum.map β γ)

namespace ComponentData

variable {S' T' : Smoothing m} {S T : Smoothing n} {α : S'.Circle → S.Circle}
  {β : T'.Circle → T.Circle} {γ : Fin m → Fin n}

lemma eqvGen_of_map {f g : Fin m → Fin m} {f' g' : Fin n → Fin n} (hγ : Function.Injective γ)
    (hf : ∀ i, f' (γ i) = γ (f i)) (hg : ∀ i, g' (γ i) = γ (g i))
    (hf' : Function.Involutive f') (hg' : Function.Involutive g') {a b : Fin m}
    (h : generatedSetoid f' g' (γ a) (γ b)) : generatedSetoid f g a b := by
  have key : ∀ x y, generatedSetoid f' g' x y →
      ((∀ a, γ a = x → ∃ b, γ b = y ∧ generatedSetoid f g a b) ∧
        ∀ b, γ b = y → ∃ a, γ a = x ∧ generatedSetoid f g a b) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact ⟨fun a ha => ⟨f a, ha ▸ (hf a).symm, .rel _ _ (.inl rfl)⟩,
          fun b hb => ⟨f b, by rw [← hf, hb, hf'],
            .symm _ _ (.rel _ _ (.inl rfl))⟩⟩
      · exact ⟨fun a ha => ⟨g a, ha ▸ (hg a).symm, .rel _ _ (.inr rfl)⟩,
          fun b hb => ⟨g b, by rw [← hg, hb, hg'],
            .symm _ _ (.rel _ _ (.inr rfl))⟩⟩
    | refl x => exact ⟨fun a ha => ⟨a, ha, .refl _⟩, fun a ha => ⟨a, ha, .refl _⟩⟩
    | symm x y _ ih =>
      exact ⟨fun a ha => let ⟨b, hb, h⟩ := ih.2 a ha; ⟨b, hb, .symm _ _ h⟩,
        fun a ha => let ⟨b, hb, h⟩ := ih.1 a ha; ⟨b, hb, .symm _ _ h⟩⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨fun a ha => let ⟨b, hb, h⟩ := ih.1 a ha; let ⟨c, hc, h'⟩ := ih'.1 b hb
          ⟨c, hc, .trans _ _ _ h h'⟩,
        fun c hc => let ⟨b, hb, h'⟩ := ih'.2 c hc; let ⟨a, ha, h⟩ := ih.2 b hb
          ⟨a, ha, .trans _ _ _ h h'⟩⟩
  obtain ⟨b', hb', h⟩ := (key _ _ h).1 a rfl
  exact hγ hb' ▸ h

lemma walls_map (p : ComponentData (Atom S' T')) :
    walls (p.map (atomMap (S := S) (T := T) α β γ)) = (walls p).image γ := by
  ext i; simp [walls, atomMap]

/-- A surface stays one when its boundary is renamed compatibly with the arcs. -/
lemma IsSurface.map {p : ComponentData (Atom S' T')} (hp : p.IsSurface) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (hS : ∀ i, S.arc (γ i) = γ (S'.arc i)) (hT : ∀ i, T.arc (γ i) = γ (T'.arc i)) :
    (p.map (atomMap (S := S) (T := T) α β γ)).IsSurface := by
  obtain ⟨hcl, g, hg⟩ := hp
  refine ⟨fun i hi => ?_, g, ?_⟩
  · rw [walls_map, Finset.mem_image] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    exact ⟨⟨_, (hcl j hj).1, (hS j).symm⟩,
      Finset.mem_image.2 ⟨_, (hcl j hj).2, (hT j).symm⟩⟩
  have h₁ : (p.map (atomMap (S := S) (T := T) α β γ)).boundary.toLeft =
      p.boundary.toLeft.image α := by
    ext; simp [atomMap]
  have h₂ : (p.map (atomMap (S := S) (T := T) α β γ)).boundary.toRight.toLeft =
      p.boundary.toRight.toLeft.image β := by
    ext; simp [atomMap]
  have cl_iff : ∀ a b, closureUnder S.arc T.arc (γ a) = closureUnder S.arc T.arc (γ b) ↔
      closureUnder S'.arc T'.arc a = closureUnder S'.arc T'.arc b := by
    intro a b
    rw [← Cobordism.orbitSet_pair, ← Cobordism.orbitSet_pair, orbitSet_eq_iff, orbitSet_eq_iff,
      ← Cobordism.generatedSetoid_iff_step, ← Cobordism.generatedSetoid_iff_step]
    refine ⟨eqvGen_of_map hγ hS hT S.arc_arc T.arc_arc, fun h => ?_⟩
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (hS x))
      · exact .rel _ _ (.inr (hT x))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h₃ : (((walls p).image γ).image (closureUnder S.arc T.arc)).card =
      ((walls p).image (closureUnder S'.arc T'.arc)).card := by
    rw [Finset.image_image]
    exact le_antisymm
      (Cobordism.card_image_le_of_factors _ fun a b h => (cl_iff a b).2 h)
      (Cobordism.card_image_le_of_factors _ fun a b h => (cl_iff a b).1 h)
  rw [boundaryCircles, h₁, h₂, walls_map, h₃, Finset.card_image_of_injective _ hα,
    Finset.card_image_of_injective _ hβ, Finset.card_image_of_injective _ hγ, map_degree]
  exact hg

end ComponentData

namespace Cobordism

section stack

variable {S' T' U' : Smoothing m} {S T U : Smoothing n}

/-- The map of the labels of two stacked cobordisms given by maps of circles and ends. -/
def stackMap (α : S'.Circle → S.Circle) (β : T'.Circle → T.Circle) (δ : U'.Circle → U.Circle)
    (γ : Fin m → Fin n) :
    S'.Circle ⊕ (T'.Circle ⊕ (U'.Circle ⊕ Fin m)) → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) :=
  Sum.map α (Sum.map β (Sum.map δ γ))

variable {α : S'.Circle → S.Circle} {β : T'.Circle → T.Circle} {δ : U'.Circle → U.Circle}
  {γ : Fin m → Fin n}

lemma map_stack_eq (f : Multiset (ComponentData (Atom S' T')))
    (g : Multiset (ComponentData (Atom T' U'))) :
    (f.map (ComponentData.map (atomMap α β γ))).map (ComponentData.map (lowerIncl (U := U))) +
      (g.map (ComponentData.map (atomMap β δ γ))).map (ComponentData.map (upperIncl (S := S))) =
    (f.map (ComponentData.map lowerIncl) + g.map (ComponentData.map upperIncl)).map
      (ComponentData.map (stackMap (S := S) (T := T) (U := U) α β δ γ)) := by
  have e₁ : lowerIncl (U := U) ∘ atomMap (S := S) (T := T) α β γ =
      stackMap α β δ γ ∘ lowerIncl (U := U') := by
    funext x; rcases x with x | x | x <;> rfl
  have e₂ : upperIncl (S := S) ∘ atomMap (S := T) (T := U) β δ γ =
      stackMap α β δ γ ∘ upperIncl (S := S') := by
    funext x; rcases x with x | x | x <;> rfl
  simp only [Multiset.map_add, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun p _ => ?_ <;>
    simp only [Function.comp_apply, ComponentData.map_map, e₁, e₂]

lemma map_comap_stackMap (p : ComponentData _) :
    (p.map (stackMap (S := S) (T := T) (U := U) (S' := S') (T' := T') (U' := U') α β δ γ)).comap
        (outerIncl (T := T)) =
      (p.comap (outerIncl (T := T'))).map (atomMap (S := S) (T := U) α δ γ) := by
  refine (map_comap_of_pullback _ (fun x => ?_) (fun c b e => ?_) p).symm
  · rcases x with x | x | x <;> rfl
  · rcases c with c | c | c | c <;> rcases b with b | b | b <;>
      simp [stackMap, outerIncl] at e <;> subst e
    exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr c), rfl, rfl⟩]

lemma compComponents_map (hα : Function.Injective α) (hβ : Function.Injective β)
    (hδ : Function.Injective δ) (hγ : Function.Injective γ)
    (f : Multiset (ComponentData (Atom S' T'))) (g : Multiset (ComponentData (Atom T' U'))) :
    compComponents (f.map (ComponentData.map (atomMap (S := S) (T := T) α β γ)))
        (g.map (ComponentData.map (atomMap (S := T) (T := U) β δ γ))) =
      (compComponents f g).map (ComponentData.map (atomMap α δ γ)) := by
  rw [compComponents, map_stack_eq,
    amalgamate_map (f := stackMap α β δ γ) (hα.sumMap (hβ.sumMap (hδ.sumMap hγ))),
    compComponents, Multiset.map_map,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => map_comap_stackMap p

/-- Two stacks whose boundaries are disjoint are glued separately. -/
lemma compComponents_add {m₂ : ℕ} {S₂ T₂ U₂ : Smoothing m₂} {α₂ : S₂.Circle → S.Circle}
    {β₂ : T₂.Circle → T.Circle} {δ₂ : U₂.Circle → U.Circle} {γ₂ : Fin m₂ → Fin n}
    (hdis : ∀ x y, stackMap (S := S) (T := T) (U := U) (S' := S') (T' := T') (U' := U')
      α β δ γ x ≠ stackMap (S' := S₂) (T' := T₂) (U' := U₂) α₂ β₂ δ₂ γ₂ y)
    (f : Multiset (ComponentData (Atom S' T'))) (g : Multiset (ComponentData (Atom T' U')))
    (f₂ : Multiset (ComponentData (Atom S₂ T₂))) (g₂ : Multiset (ComponentData (Atom T₂ U₂))) :
    compComponents
        (f.map (ComponentData.map (atomMap α β γ)) + f₂.map (ComponentData.map (atomMap α₂ β₂ γ₂)))
        (g.map (ComponentData.map (atomMap (S := T) (T := U) β δ γ)) +
          g₂.map (ComponentData.map (atomMap β₂ δ₂ γ₂))) =
      compComponents (f.map (ComponentData.map (atomMap (S := S) (T := T) α β γ)))
          (g.map (ComponentData.map (atomMap β δ γ))) +
        compComponents (f₂.map (ComponentData.map (atomMap (S := S) (T := T) α₂ β₂ γ₂)))
          (g₂.map (ComponentData.map (atomMap β₂ δ₂ γ₂))) := by
  set f₁' := f.map (ComponentData.map (atomMap (S := S) (T := T) α β γ)) with hf₁
  set f₂' := f₂.map (ComponentData.map (atomMap (S := S) (T := T) α₂ β₂ γ₂)) with hf₂
  set g₁' := g.map (ComponentData.map (atomMap (S := T) (T := U) β δ γ)) with hg₁
  set g₂' := g₂.map (ComponentData.map (atomMap (S := T) (T := U) β₂ δ₂ γ₂)) with hg₂
  simp only [compComponents, Multiset.map_add]
  rw [add_add_add_comm, ← Multiset.map_add (f := ComponentData.comap _),
    amalgamate_add_of_not_meets]
  simp only [hf₁, hf₂, hg₁, hg₂, map_stack_eq, Multiset.mem_map]
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
  obtain ⟨a, ha, hb⟩ := meets_iff.1 hpq
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hb
  exact hdis x y hy.symm

end stack

section sideBySide

variable {S T U : Smoothing n} {C : Type} [Fintype C] [DecidableEq C]

lemma countP_map_atomMap {S' T' : Smoothing m} {S T : Smoothing n} {α : S'.Circle → S.Circle}
    {β : T'.Circle → T.Circle} {γ : Fin m → Fin n} (hα : Function.Injective α)
    (hβ : Function.Injective β) (hγ : Function.Injective γ) (f : Cobordism S' T')
    (a : Atom S' T') :
    (f.components.map (ComponentData.map (atomMap α β γ))).countP
      (fun p => atomMap (S := S) (T := T) α β γ a ∈ p.boundary) = 1 := by
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simp only [map_boundary]
  have hinj : Function.Injective (atomMap (S := S) (T := T) α β γ) :=
    hα.sumMap (hβ.sumMap hγ)
  simpa only [Finset.mem_image, hinj.eq_iff, exists_eq_right] using f.countP_eq_one a

lemma countP_map_atomMap_eq_zero {S' T' : Smoothing m} {S T : Smoothing n}
    {φ : Atom S' T' → Atom S T} (f : Multiset (ComponentData (Atom S' T'))) (a : Atom S T)
    (h : ∀ x, φ x ≠ a) :
    (f.map (ComponentData.map φ)).countP (fun p => a ∈ p.boundary) = 0 := by
  simp only [Multiset.countP_eq_zero, Multiset.mem_map]
  rintro _ ⟨p, -, rfl⟩ ha
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 ha
  exact h x hx

/-- A cobordism of smoothings with a cobordism from further circles to nothing beside it: their
disjoint union, as cobordisms are abstract surfaces. -/
def sideBySide (g : Cobordism T U) (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    Cobordism (T.addCircles C) U where
  components := g.components.map (ComponentData.map (atomMap inl id id)) +
    P.components.map (ComponentData.map (atomMap inr Fin.elim0 Fin.elim0))
  countP_eq_one a := by
    rw [Multiset.countP_add]
    rcases a with (c | c) | c | i
    · rw [countP_map_atomMap_eq_zero P.components]
      · exact countP_map_atomMap (S := T.addCircles C) inl_injective Function.injective_id
          Function.injective_id g (inl c)
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero g.components, zero_add]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U) inr_injective
          (by exact fun x => x.elim0) (by exact fun x => x.elim0) P (inl c)
      · rintro (x | x | x) <;> simp [atomMap]
    · rw [countP_map_atomMap_eq_zero P.components]
      · exact countP_map_atomMap (S := T.addCircles C) inl_injective Function.injective_id
          Function.injective_id g (inr (inl c))
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero P.components]
      · exact countP_map_atomMap (S := T.addCircles C) inl_injective Function.injective_id
          Function.injective_id g (inr (inr i))
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
  isSurface p hp := by
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (g.isSurface q hq).map inl_injective Function.injective_id Function.injective_id
        (fun _ => rfl) fun _ => rfl
    · exact (P.isSurface q hq).map inr_injective (by exact fun x => x.elim0)
        (by exact fun x => x.elim0) (fun x => x.elim0) fun x => x.elim0

/-- A cobordism of smoothings with the product cobordism on further circles beside it. -/
def addCircles (g : Cobordism T U) (C : Type) [Fintype C] [DecidableEq C] :
    Cobordism (T.addCircles C) (U.addCircles C) where
  components := g.components.map (ComponentData.map (atomMap inl inl id)) +
    (idComponents (Smoothing.ofCircles C)).map (ComponentData.map (atomMap inr inr Fin.elim0))
  countP_eq_one a := by
    rw [Multiset.countP_add]
    rcases a with (c | c) | (c | c) | i
    · rw [countP_map_atomMap_eq_zero (idComponents (Smoothing.ofCircles C))]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U.addCircles C) inl_injective
          inl_injective Function.injective_id g (inl c)
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero g.components, zero_add]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U.addCircles C) inr_injective
          inr_injective (by exact fun x => x.elim0) (Cobordism.id (Smoothing.ofCircles C)) (inl c)
      · rintro (x | x | x) <;> simp [atomMap]
    · rw [countP_map_atomMap_eq_zero (idComponents (Smoothing.ofCircles C))]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U.addCircles C) inl_injective
          inl_injective Function.injective_id g (inr (inl c))
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
    · rw [countP_map_atomMap_eq_zero g.components, zero_add]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U.addCircles C) inr_injective
          inr_injective (by exact fun x => x.elim0) (Cobordism.id (Smoothing.ofCircles C)) (inr (inl c))
      · rintro (x | x | x) <;> simp [atomMap]
    · rw [countP_map_atomMap_eq_zero (idComponents (Smoothing.ofCircles C))]
      · exact countP_map_atomMap (S := T.addCircles C) (T := U.addCircles C) inl_injective
          inl_injective Function.injective_id g (inr (inr i))
      · rintro (x | x | x) <;> first | exact x.elim0 | simp [atomMap]
  isSurface p hp := by
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (g.isSurface q hq).map inl_injective inl_injective Function.injective_id
        (fun _ => rfl) fun _ => rfl
    · exact (isSurface_idComponents hq).map inr_injective inr_injective
        (by exact fun x => x.elim0)
        (fun x => x.elim0) fun x => x.elim0

variable (g : Cobordism T U) (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty)

lemma components_eq_map_add : g.components =
    g.components.map (ComponentData.map (atomMap (S := T) (T := U) id id id)) +
      (idComponents Smoothing.empty).map
        (ComponentData.map (atomMap Fin.elim0 Fin.elim0 Fin.elim0)) := by
  have h₀ : idComponents Smoothing.empty = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun p hp => ?_
    simp only [idComponents, Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with ⟨c, -, -⟩ | ⟨c, -, -⟩ <;> exact c.elim0
  have h₁ : atomMap (S := T) (T := U) (S' := T) (T' := U) id id id = id := by
    funext x; rcases x with x | x | x <;> rfl
  rw [h₀, Multiset.map_zero, add_zero, h₁]
  exact (Multiset.map_id' _).symm.trans
    (Multiset.map_congr rfl fun p _ => (ComponentData.map_id p).symm)

lemma sideBySide_id_comp : (sideBySide (Cobordism.id T) P).comp g = sideBySide g P := by
  apply Cobordism.ext
  conv_lhs => rw [comp_components, components_eq_map_add g]
  simp only [sideBySide, id_components]
  rw [compComponents_add, compComponents_map inl_injective Function.injective_id
      Function.injective_id Function.injective_id,
    compComponents_map inr_injective (by exact fun x => x.elim0)
      (by exact fun x => x.elim0) (by exact fun x => x.elim0)]
  · rw [← id_components, ← id_components, ← comp_components, ← comp_components,
      Cobordism.id_comp, Cobordism.comp_id]
  · rintro (x | x | x | x) (y | y | y | y) <;> first | exact y.elim0 | simp [stackMap]

lemma addCircles_comp_sideBySide :
    (addCircles g C).comp (sideBySide (Cobordism.id U) P) = sideBySide g P := by
  apply Cobordism.ext
  simp only [comp_components, sideBySide, addCircles, id_components]
  rw [compComponents_add, compComponents_map inl_injective inl_injective
      Function.injective_id Function.injective_id,
    compComponents_map inr_injective inr_injective (by exact fun x => x.elim0)
      (by exact fun x => x.elim0)]
  · rw [← id_components, ← id_components, ← comp_components, ← comp_components,
      Cobordism.comp_id, Cobordism.id_comp]
  · rintro (x | x | x | x) (y | y | y | y) <;> first | exact y.elim0 | simp [stackMap]

lemma sideBySide_comp {V : Smoothing n} (g' : Cobordism U V) :
    (sideBySide g P).comp g' = sideBySide (g.comp g') P := by
  rw [← sideBySide_id_comp g P, Cobordism.assoc, sideBySide_id_comp]

end sideBySide

end Cobordism

end Canon.BarNatan
