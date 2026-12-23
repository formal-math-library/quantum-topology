import Canon.TangleGeneral.Local.Proofs.Grid
import Mathlib.Order.Interval.Finset.Fin

/-!
# Subdiagrams containing the unit intervals of one direction

In the external product of standard simplices fix a direction `i`.  A subdiagram which contains
every simplex whose span in the direction `i` is at most a unit interval, and with a simplex every
simplex with a smaller span there and fewer vertices in the other directions, includes locally:
this is the Segal condition in the direction `i`, with nothing assumed about the other directions.

The subdiagram grows by one face at a time.  A smallest missing face is a box in the direction `i`
of length at least two, and it is glued along the faces that miss an end or a vertex of another
direction.

## Main definitions

* `TangleGeneral.Local.simplexProduct m`: the external product of standard simplices.
* `TangleGeneral.Local.vertices z j`: the vertices of a simplex in a direction.

## Main results

* `TangleGeneral.Local.isLocal_of_unitIntervals`.
-/

open CategoryTheory Simplicial Opposite
open SSet.stdSimplex (asOrderHom objEquiv)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- The external product of standard simplices of the given dimensions. -/
abbrev simplexProduct (m : Fin N → ℕ) : Diagram N :=
  gridProduct fun j ↦ (Δ[m j] : SSet.{0})

variable {m c : Fin N → ℕ} {K K' : (Fin N → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ}

/-- The vertices of a simplex of an external product in one direction. -/
def vertices (z : ((simplexProduct m).obj K).obj l) (j : Fin N) : Finset (Fin (m j + 1)) :=
  Finset.univ.image (asOrderHom (z j))

/-- A simplex has a vertex in each direction. -/
theorem nonempty_vertices (z : ((simplexProduct m).obj K).obj l) (j : Fin N) :
    (vertices z j).Nonempty :=
  Finset.univ_nonempty.image _

/-- The vertices lie between the first and the last one. -/
theorem vertices_subset_Icc (z : ((simplexProduct m).obj K).obj l) (j : Fin N) :
    vertices z j ⊆ Finset.Icc (asOrderHom (z j) 0) (asOrderHom (z j) (Fin.last _)) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_Icc.2
    ⟨(asOrderHom (z j)).monotone (Fin.zero_le y), (asOrderHom (z j)).monotone (Fin.le_last y)⟩

/-- The map of external products given by order embeddings of the vertices in each direction. -/
def vertexEmbMap (e : ∀ j, Fin (c j + 1) ↪o Fin (m j + 1)) :
    simplexProduct c ⟶ simplexProduct m where
  app K := (Functor.const SimplexCategoryᵒᵖ).map (↾fun z j ↦
    (SSet.stdSimplex.map (SimplexCategory.mkHom (e j).toOrderHom)).app (op (K.unop j)) (z j))
  naturality K K' a := by
    ext l z
    exact funext fun j ↦ (NatTrans.naturality_apply
      (SSet.stdSimplex.map (SimplexCategory.mkHom (e j).toOrderHom)) (a.unop j).op (z j)).symm

variable (e : ∀ j, Fin (c j + 1) ↪o Fin (m j + 1))

/-- The vertices of an embedded simplex are the images of its vertices. -/
theorem vertices_vertexEmbMap (z : ((simplexProduct c).obj K).obj l) (j : Fin N) :
    vertices (((vertexEmbMap e).app K).app l z) j = (vertices z j).image (e j) :=
  (Finset.image_image (s := Finset.univ) (f := asOrderHom (z j)) (g := e j)).symm

/-- Embedded simplices agree only when they are equal. -/
theorem injective_vertexEmbMap :
    Function.Injective (((vertexEmbMap e).app K).app l) := fun _ _ h ↦ funext fun j ↦
  objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    (e j).injective (congrArg (fun z ↦ asOrderHom (z j) x) h :))))

/-- A simplex whose vertices are images of embedded ones is an embedded simplex. -/
theorem exists_vertexEmbMap_eq (z : ((simplexProduct m).obj K).obj l)
    (hz : ∀ j, ∀ x ∈ vertices z j, ∃ y, e j y = x) :
    ∃ y, ((vertexEmbMap e).app K).app l y = z := by
  choose f hf using fun (j : Fin N) (x : Fin ((K.unop j).len + 1)) ↦
    hz j _ (Finset.mem_image_of_mem (asOrderHom (z j)) (Finset.mem_univ x))
  have hmono : ∀ j, Monotone (f j) := fun j a b hab ↦ (e j).le_iff_le.1 <| by
    rw [hf, hf]
    exact (asOrderHom (z j)).monotone hab
  exact ⟨fun j ↦ objEquiv.symm (SimplexCategory.Hom.mk ⟨f j, hmono j⟩), funext fun j ↦
    objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hf j))))⟩

variable (U : Sub (simplexProduct m)) (i : Fin N)

/-- Every simplex with vertices among the given ones lies in the subdiagram. -/
def ContainsFace (G : ∀ j, Finset (Fin (m j + 1))) : Prop :=
  ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((simplexProduct m).obj K).obj l), (∀ j, vertices z j ⊆ G j) → U.Mem z

/-- A face is a box in a direction when it contains the vertices between two of its vertices
there. -/
def IsBoxIn (G : ∀ j, Finset (Fin (m j + 1))) : Prop :=
  ∀ a ∈ G i, ∀ b ∈ G i, Finset.Icc a b ⊆ G i

/-- Membership passes to simplices with a smaller span in the direction and fewer vertices in the
other directions. -/
def IsSpanMonotone : Prop :=
  ∀ {K K' : (Fin N → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ}
    (f : ((simplexProduct m).obj K).obj l) (g : ((simplexProduct m).obj K').obj l'),
    vertices f i ⊆ Finset.Icc (asOrderHom (g i) 0) (asOrderHom (g i) (Fin.last _)) →
      (∀ j, j ≠ i → vertices f j ⊆ vertices g j) → U.Mem g → U.Mem f

/-- The faces along which a face is glued: those missing the first or the last vertex in the
direction `i`, or a vertex of another direction. -/
def endSides (c : Fin N → ℕ) (i : Fin N) : ∀ j, (Δ[c j] : SSet.{0}).Subcomplex :=
  Function.update (fun j ↦ SSet.boundary (c j)) i
    (SSet.stdSimplex.face {0}ᶜ ⊔ SSet.stdSimplex.face {Fin.last (c i)}ᶜ)

/-- A simplex lies in the glued faces of the direction `i` when it misses an end. -/
theorem mem_endSides_self (y : ((simplexProduct c).obj K).obj l) :
    y i ∈ (endSides c i i).obj (op (K.unop i)) ↔
      0 ∉ vertices y i ∨ Fin.last (c i) ∉ vertices y i := by
  have key : ∀ a : Fin (c i + 1),
      y i ∈ (SSet.stdSimplex.face {a}ᶜ).obj (op (K.unop i)) ↔ a ∉ vertices y i := fun a ↦
    ⟨fun h hm ↦ Finset.notMem_compl.2 (Finset.mem_singleton_self a) (h hm),
      fun h x hx ↦ Finset.mem_compl.2 fun hxa ↦ h (Finset.mem_singleton.1 hxa ▸ hx)⟩
  rw [endSides, Function.update_self]
  exact or_congr (key 0) (key _)

/-- A simplex lies in the glued faces of another direction when it misses a vertex there. -/
theorem mem_endSides_of_ne {j : Fin N} (hj : j ≠ i) (y : ((simplexProduct c).obj K).obj l) :
    y j ∈ (endSides c i j).obj (op (K.unop j)) ↔ vertices y j ≠ Finset.univ := by
  rw [endSides, Function.update_of_ne hj]
  refine Iff.trans (b := ¬ Function.Surjective (asOrderHom (y j))) Iff.rfl (not_congr ?_)
  exact ⟨fun h ↦ Finset.eq_univ_of_forall fun x ↦
      Finset.mem_image.2 ((h x).imp fun a ha ↦ ⟨Finset.mem_univ a, ha⟩),
    fun h x ↦ (Finset.mem_image.1 (h ▸ Finset.mem_univ x)).imp fun _ ha ↦ ha.2⟩

variable {U i}

/-- In a minimal missing box the simplices outside the subdiagram have all the vertices in the
other directions and span the box in the given one. -/
theorem vertices_eq_of_minimal {G : ∀ j, Finset (Fin (m j + 1))} (hbox : IsBoxIn i G)
    (hmin : ∀ ⦃H⦄, IsBoxIn i H ∧ ¬ ContainsFace U H → H ≤ G → G ≤ H)
    (z : ((simplexProduct m).obj K).obj l) (hz : ∀ j, vertices z j ⊆ G j) (hzU : ¬ U.Mem z) :
    (∀ j, j ≠ i → vertices z j = G j) ∧
      G i = Finset.Icc (asOrderHom (z i) 0) (asOrderHom (z i) (Fin.last _)) := by
  classical
  let H := Function.update (vertices z) i
    (Finset.Icc (asOrderHom (z i) 0) (asOrderHom (z i) (Fin.last _)))
  have hle : H ≤ G := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · rw [show H j = _ from Function.update_self ..]
      exact hbox _ (hz j (Finset.mem_image_of_mem _ (Finset.mem_univ _))) _
        (hz j (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rw [show H j = _ from Function.update_of_ne hj ..]
      exact hz j
  have hHbox : IsBoxIn i H := fun a ha b hb ↦ by
    rw [show H i = _ from Function.update_self ..] at ha hb ⊢
    exact Finset.Icc_subset_Icc (Finset.mem_Icc.1 ha).1 (Finset.mem_Icc.1 hb).2
  have hH : ¬ ContainsFace U H := fun h ↦ hzU <| h z fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · rw [show H j = _ from Function.update_self ..]
      exact vertices_subset_Icc z j
    · rw [show H j = _ from Function.update_of_ne hj ..]
  have heq : H = G := le_antisymm hle (hmin ⟨hHbox, hH⟩ hle)
  exact ⟨fun j hj ↦ heq ▸ (Function.update_of_ne hj ..).symm,
    heq ▸ Function.update_self ..⟩

/-- The preimage of the subdiagram in a minimal missing box is the union of the faces along which
it is glued. -/
theorem preimage_vertexEmbMap_eq {G : ∀ j, Finset (Fin (m j + 1))} (hU : IsSpanMonotone U i)
    (hbox : IsBoxIn i G) (hG : ¬ ContainsFace U G)
    (hmin : ∀ ⦃H⦄, IsBoxIn i H ∧ ¬ ContainsFace U H → H ≤ G → G ≤ H)
    (e : ∀ j, Fin (c j + 1) ↪o Fin (m j + 1))
    (he : ∀ j, (Finset.univ : Finset (Fin (c j + 1))).image (e j) = G j) :
    Sub.preimage (vertexEmbMap e) U = gridSides (endSides c i) := by
  classical
  have hin : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y : ((simplexProduct c).obj K).obj l) (j : Fin N),
        vertices (((vertexEmbMap e).app K).app l y) j ⊆ G j := fun y j ↦ by
    rw [vertices_vertexEmbMap, ← he j]
    exact Finset.image_subset_image (Finset.subset_univ _)
  refine Sub.ext fun {K l} y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hy'
    have hy'' : ∀ j, y j ∉ (endSides c i j).obj (op (K.unop j)) := fun j h ↦ hy' ⟨j, h⟩
    refine hG fun z hz ↦ hU z _ ?_ (fun j hj ↦ ?_) hy
    · obtain ⟨h0, h1⟩ := not_or.1 ((mem_endSides_self i y).not.1 (hy'' i))
      obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.1 (not_not.1 h0)
      obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.1 (not_not.1 h1)
      intro x hx
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ((he i).ge (hz i hx))
      refine Finset.mem_Icc.2 ⟨(e i).monotone ?_, (e i).monotone ?_⟩
      · exact ((asOrderHom (y i)).monotone (Fin.zero_le x₀)).trans
          (hx₀.le.trans (Fin.zero_le w))
      · exact (Fin.le_last w).trans
          (hx₁.ge.trans ((asOrderHom (y i)).monotone (Fin.le_last x₁)))
    · refine (hz j).trans ?_
      rw [vertices_vertexEmbMap,
        not_not.1 ((mem_endSides_of_ne i hj y).not.1 (hy'' j)), he j]
  · by_contra hyU
    obtain ⟨hother, hself⟩ := vertices_eq_of_minimal hbox hmin _ (hin y) hyU
    obtain ⟨j, hj⟩ := hy
    rcases eq_or_ne j i with rfl | hji
    · have hmem : ∀ x, e j x ∈ G j := fun x ↦
        (he j).subset (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      have h0 : 0 ∈ vertices y j := by
        have h : e j (asOrderHom (y j) 0) ≤ e j 0 :=
          (Finset.mem_Icc.1 (hself.subset (hmem 0))).1
        exact Finset.mem_image.2 ⟨0, Finset.mem_univ _,
          le_antisymm ((e j).le_iff_le.1 h) (Fin.zero_le _)⟩
      have h1 : Fin.last (c j) ∈ vertices y j := by
        have h : e j (Fin.last _) ≤ e j (asOrderHom (y j) (Fin.last _)) :=
          (Finset.mem_Icc.1 (hself.subset (hmem (Fin.last _)))).2
        exact Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _,
          le_antisymm (Fin.le_last _) ((e j).le_iff_le.1 h)⟩
      exact ((mem_endSides_self j y).1 hj).elim (fun h ↦ h h0) fun h ↦ h h1
    · refine (mem_endSides_of_ne i hji y).1 hj ?_
      refine Finset.image_injective (e j).injective ?_
      rw [← vertices_vertexEmbMap, hother j hji, he]

/-- Adding a box keeps a subdiagram span monotone. -/
theorem isSpanMonotone_union_range {G : ∀ j, Finset (Fin (m j + 1))} (hU : IsSpanMonotone U i)
    (hbox : IsBoxIn i G) (e : ∀ j, Fin (c j + 1) ↪o Fin (m j + 1))
    (he : ∀ j, (Finset.univ : Finset (Fin (c j + 1))).image (e j) = G j) :
    IsSpanMonotone (Sub.union U (Sub.range (vertexEmbMap e))) i := fun f g hfi hfj hg ↦ by
  rcases hg with hg | ⟨y, rfl⟩
  · exact Or.inl (hU f g hfi hfj hg)
  · have hin : ∀ j, vertices (((vertexEmbMap e).app _).app _ y) j ⊆ G j := fun j ↦ by
      rw [vertices_vertexEmbMap, ← he j]
      exact Finset.image_subset_image (Finset.subset_univ _)
    refine Or.inr (exists_vertexEmbMap_eq e f fun j x hx ↦
      (Finset.mem_image.1 ((he j).ge (?_ : x ∈ G j))).imp fun _ h ↦ h.2)
    rcases eq_or_ne j i with rfl | hj
    · exact hfi.trans (hbox _ (hin j (Finset.mem_image_of_mem _ (Finset.mem_univ _))) _
        (hin j (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hx
    · exact (hfj j hj).trans (hin j) hx

/-- The inclusion of a span monotone subdiagram containing the unit intervals is local. -/
theorem isLocal_of_unitIntervals
    (hU : IsSpanMonotone U i)
    (hunit : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (f : ((simplexProduct m).obj K).obj l),
      (asOrderHom (f i) (Fin.last _) : ℕ) ≤ asOrderHom (f i) 0 + 1 → U.Mem f) :
    IsLocal U.ι := by
  classical
  generalize hn : (Finset.univ.filter fun G ↦ ¬ ContainsFace U G).card = n
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hall : ContainsFace U fun _ ↦ Finset.univ
    · obtain rfl : U = Sub.full (simplexProduct m) :=
        Sub.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall z fun _ ↦ Finset.subset_univ _⟩
      have := Sub.isIso_ι_full (simplexProduct m)
      exact isLocal_of_isIso _
    obtain ⟨G, ⟨hbox, hG⟩, hmin⟩ := (Set.toFinite {G | IsBoxIn i G ∧ ¬ ContainsFace U G})
      |>.exists_minimal ⟨_, fun _ _ _ _ ↦ Finset.subset_univ _, hall⟩
    obtain ⟨K₁, l₁, z₁, hz₁, hz₁U⟩ : ∃ (K : (Fin N → SimplexCategory)ᵒᵖ)
        (l : SimplexCategoryᵒᵖ) (z : ((simplexProduct m).obj K).obj l),
        (∀ j, vertices z j ⊆ G j) ∧ ¬ U.Mem z := by
      simpa [ContainsFace] using hG
    have hne : ∀ j, (G j).Nonempty := fun j ↦ (nonempty_vertices z₁ j).mono (hz₁ j)
    let c : Fin N → ℕ := fun j ↦ (G j).card - 1
    let e : ∀ j, Fin (c j + 1) ↪o Fin (m j + 1) := fun j ↦
      (G j).orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.2 (hne j))).symm
    have he : ∀ j, (Finset.univ : Finset (Fin (c j + 1))).image (e j) = G j := fun j ↦
      Finset.image_orderEmbOfFin_univ _ _
    have hrange : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
        (z : ((simplexProduct m).obj K).obj l), (∀ j, vertices z j ⊆ G j) →
          ∃ y, ((vertexEmbMap e).app K).app l y = z := fun z hz ↦
      exists_vertexEmbMap_eq e z fun j x hx ↦
        (Finset.mem_image.1 ((he j).ge (hz j hx))).imp fun _ h ↦ h.2
    -- the missing face is long in the direction
    have hlen : 2 ≤ c i := by
      have h := mt (hunit z₁) hz₁U
      have := congrArg Finset.card (vertices_eq_of_minimal hbox hmin z₁ hz₁ hz₁U).2
      rw [Fin.card_Icc] at this
      change 2 ≤ (G i).card - 1
      omega
    have hend : SSet.innerAnodyneExtensions (endSides c i i).ι := by
      rw [endSides, Function.update_self]
      exact innerAnodyne_ends hlen
    let W := Sub.union U (Sub.range (vertexEmbMap e))
    have hUW : U ≤ W := fun _ _ _ h ↦ Or.inl h
    have hstep : IsLocal (Sub.homOfLE hUW) :=
      Sub.isLocal_of_attach (vertexEmbMap e) hUW (fun y ↦ Or.inr ⟨y, rfl⟩) (fun _ h ↦ h)
        (fun _ _ _ _ h ↦ injective_vertexEmbMap e h)
        (preimage_vertexEmbMap_eq hU hbox hG hmin e he ▸ isLocal_gridSides (i := i) hend)
    have hW : IsSpanMonotone W i := isSpanMonotone_union_range hU hbox e he
    refine Sub.isLocal_ι_of_le hUW hstep
      (ih _ ?_ hW (fun f hf ↦ Or.inl (hunit f hf)) rfl)
    rw [← hn]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun H hH ↦ ?_).2
      ⟨G, by simp [hG], ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact fun h ↦ hH fun z hz ↦ Or.inl (h z hz)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact fun z hz ↦ Or.inr (hrange z hz)

end TangleGeneral.Local
