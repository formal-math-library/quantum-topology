/-
Fillings that differ by a pentagon on the translates of one face.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Renaming
import Canon.ThreeDIndex.Invariance.Proofs.Lift.PentagonSides

/-!
# The pentagon step for fillings

Two fillings of one shape have the same lists off the translates of one face; there the lists are
translates of lists that agree but for two members against three, the two ways around a pentagon.
Matched segments show that the two developments differ by a lifted 2–3 move, so they are linked.

## Main definitions

* `SpineCalculus.Development.IsPentagonFilling`

## Main results

* `SpineCalculus.Development.IsPentagonFilling.isIndexLinked`
-/

noncomputable section

open Finset Function Equiv TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open SpineCalculus.PolygonFlips SpineCalculus.MoveTransport
open scoped Manifold OnePoint

namespace SpineCalculus

namespace PolygonFlips

/-- The triangulations after layers on the same vertices determine those before. -/
theorem eq_of_getLast?_layerSeq_eq {ι : Type*} [DecidableEq ι] {A A' : Triangles ι}
    {l : List (Finset ι)} (h : (layerSeq A l).getLast? = (layerSeq A' l).getLast?) : A = A' := by
  induction l generalizing A A' with
  | nil => simpa [layerSeq] using h
  | cons Q l ih =>
    have hne : ∀ B : Triangles ι, layerSeq B l ≠ [] := fun B => by cases l <;> simp [layerSeq]
    simp only [layerSeq, List.getLast?_cons, List.getLast?_eq_some_getLast (hne _),
        Option.getD_some,
      Option.some.injEq] at h
    have hAQ := ih (A := flipAcross A Q) (A' := flipAcross A' Q) (by
      rw [List.getLast?_eq_some_getLast (hne _), List.getLast?_eq_some_getLast (hne _), h])
    ext T
    have := Finset.ext_iff.1 hAQ T
    simp only [flipAcross, mem_union, mem_sdiff] at this
    tauto

end PolygonFlips

namespace Development

variable {M : Type*} [TopologicalSpace M] {T T' : GluedTetrahedra M} {G P κ : Type*} [Group G]
  [MulAction G P] [DecidableEq P]

/-- The lists of the fillings agree off the faces `tr γ`; there they are the translates of lists
that differ by the two ways around the pentagon `a b c d e`. -/
structure IsPentagonFilling (K : CellShape P κ) (D : Development T G P) (D' : Development T' G P)
    (solid : Finset P → Set (G × T.Tet)) (list : κ → List (G × T.Tet))
    (solid' : Finset P → Set (G × T'.Tet)) (list' : κ → List (G × T'.Tet)) (tr : G → κ)
    (pre post : List (G × T.Tet)) (L₁ L₂ : G × T.Tet) (pre' post' : List (G × T'.Tet))
    (M₁ M₂ M₃ : G × T'.Tet) (a b c d e : P) : Prop where
  shape : IsShape K
  filled : IsFilledBy K D.liftVert D.liftNb solid list
  filled' : IsFilledBy K D'.liftVert D'.liftNb solid' list'
  solid_eq : ∀ Q, tetVerts D.liftVert '' solid Q = tetVerts D'.liftVert '' solid' Q
  solid_mul : ∀ (γ : G) Q, ∀ L ∈ solid Q, (γ * L.1, L.2) ∈ solid (Q.image (γ • ·))
  solid_mul' : ∀ (γ : G) Q, ∀ L ∈ solid' Q, (γ * L.1, L.2) ∈ solid' (Q.image (γ • ·))
  same : ∀ i ∉ Set.range tr,
    (list i).map (tetVerts D.liftVert) = (list' i).map (tetVerts D'.liftVert)
  injective : Injective tr
  list_tr : ∀ γ, list (tr γ) = (pre ++ L₁ :: L₂ :: post).map fun L => (γ * L.1, L.2)
  list_tr' : ∀ γ, list' (tr γ) = (pre' ++ M₁ :: M₂ :: M₃ :: post').map fun L => (γ * L.1, L.2)
  pre_eq : pre.map (tetVerts D.liftVert) = pre'.map (tetVerts D'.liftVert)
  post_eq : post.map (tetVerts D.liftVert) = post'.map (tetVerts D'.liftVert)
  nodup : [a, b, c, d, e].Nodup
  verts : [L₁, L₂].map (tetVerts D.liftVert) = [({a, b, c, d} : Finset P), {a, b, d, e}]
  verts' : [M₁, M₂, M₃].map (tetVerts D'.liftVert) =
    [({a, c, d, e} : Finset P), {a, b, c, e}, {b, c, d, e}]
  start : ∀ (γ : G) (A : Triangles P),
    (A : Set (Finset P)) =
      sideVerts D.liftVert '' sidesOn D.liftVert (solid (K.fst (tr γ))) (K.face (tr γ)) →
    ∃ X, Disjoint X (fan (γ • a) (γ • b) (γ • c) (γ • d) (γ • e) ∪
        fan (γ • d) (γ • e) (γ • a) (γ • b) (γ • c) ∪ fan (γ • b) (γ • c) (γ • d) (γ • e) (γ • a) ∪
        fan (γ • c) (γ • d) (γ • e) (γ • a) (γ • b) ∪
        fan (γ • e) (γ • a) (γ • b) (γ • c) (γ • d)) ∧
      (layerSeq A ((pre.map fun L => (γ * L.1, L.2)).map (tetVerts D.liftVert))).getLast? =
        some (fan (γ • a) (γ • b) (γ • c) (γ • d) (γ • e) ∪ X)

namespace IsPentagonFilling

variable {K : CellShape P κ} {D : Development T G P} {D' : Development T' G P}
  {solid : Finset P → Set (G × T.Tet)} {list : κ → List (G × T.Tet)}
  {solid' : Finset P → Set (G × T'.Tet)} {list' : κ → List (G × T'.Tet)} {tr : G → κ}
  {pre post : List (G × T.Tet)} {L₁ L₂ : G × T.Tet} {pre' post' : List (G × T'.Tet)}
  {M₁ M₂ M₃ : G × T'.Tet} {a b c d e : P}

/-- The tetrahedra outside the pentagon that correspond: solid ones with the same vertices and
members of the lists at one place. -/
def Keep (_h : IsPentagonFilling K D D' solid list solid' list' tr pre post L₁ L₂ pre' post' M₁ M₂
    M₃ a b c d e) (L : G × T.Tet) (L' : G × T'.Tet) : Prop :=
  (∃ Q, L ∈ solid Q ∧ L' ∈ solid' Q ∧ tetVerts D.liftVert L = tetVerts D'.liftVert L') ∨
    (∃ i ∉ Set.range tr, (L, L') ∈ (list i).zip (list' i)) ∨
    ∃ γ : G, ∃ x ∈ pre.zip pre' ++ post.zip post',
      L = (γ * x.1.1, x.1.2) ∧ L' = (γ * x.2.1, x.2.2)

/-- Corresponding tetrahedra, or translates of members of the two ways around the pentagon. -/
def Rel (h : IsPentagonFilling K D D' solid list solid' list' tr pre post L₁ L₂ pre' post' M₁ M₂ M₃
    a b c d e) (L : G × T.Tet) (L' : G × T'.Tet) : Prop :=
  h.Keep L L' ∨ ∃ γ : G, ∃ x ∈ [L₁, L₂], ∃ y ∈ [M₁, M₂, M₃],
    L = (γ * x.1, x.2) ∧ L' = (γ * y.1, y.2)

variable (h : IsPentagonFilling K D D' solid list solid' list' tr pre post L₁ L₂ pre' post' M₁ M₂
    M₃ a b c d e)
include h

/-- The members at a translate of the face. -/
theorem mem_tr {γ : G} {x : G × T.Tet} (hx : x ∈ pre ++ L₁ :: L₂ :: post) :
    (γ * x.1, x.2) ∈ list (tr γ) :=
  h.list_tr γ ▸ List.mem_map_of_mem (f := fun L : G × T.Tet => (γ * L.1, L.2)) hx

/-- The members of the first list at the face stand there once. -/
theorem nodup_list : (pre ++ L₁ :: L₂ :: post).Nodup ∧ (pre' ++ M₁ :: M₂ :: M₃ :: post').Nodup :=
  ⟨(h.list_tr 1 ▸ h.filled.nodup (tr 1) :).of_map _,
    (h.list_tr' 1 ▸ h.filled'.nodup (tr 1) :).of_map _⟩

/-- The parts before and after the pentagon have equal lengths. -/
theorem length_eq : pre.length = pre'.length ∧ post.length = post'.length :=
  ⟨by simpa using congrArg List.length h.pre_eq, by simpa using congrArg List.length h.post_eq⟩

/-- Translated parts have the same vertices. -/
theorem map_verts_mul (γ : G) :
    (pre.map fun L => (γ * L.1, L.2)).map (tetVerts D.liftVert) =
        (pre'.map fun L => (γ * L.1, L.2)).map (tetVerts D'.liftVert) ∧
      (post.map fun L => (γ * L.1, L.2)).map (tetVerts D.liftVert) =
        (post'.map fun L => (γ * L.1, L.2)).map (tetVerts D'.liftVert) := by
  simp only [List.map_map, Function.comp_def, tetVerts_mul]
  exact ⟨by simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (Finset.image (γ • ·))) h.pre_eq,
    by simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (Finset.image (γ • ·))) h.post_eq⟩

/-- Two members of the lists at translated faces that are equal are one member. -/
theorem eq_of_mul_eq {γ δ : G} {x y : G × T.Tet} (hx : x ∈ pre ++ L₁ :: L₂ :: post)
    (hy : y ∈ pre ++ L₁ :: L₂ :: post) (he : (γ * x.1, x.2) = (δ * y.1, y.2)) :
    γ = δ ∧ x = y := by
  obtain rfl : γ = δ := h.injective
    (h.filled.index_eq h.shape (h.mem_tr hx) (he.symm ▸ h.mem_tr hy :))
  exact ⟨rfl, Prod.ext (mul_left_cancel (congrArg Prod.fst he :)) (congrArg Prod.snd he :)⟩

/-- Two members of the second lists at translated faces that are equal are one member. -/
theorem eq_of_mul_eq' {γ δ : G} {x y : G × T'.Tet} (hx : x ∈ pre' ++ M₁ :: M₂ :: M₃ :: post')
    (hy : y ∈ pre' ++ M₁ :: M₂ :: M₃ :: post') (he : (γ * x.1, x.2) = (δ * y.1, y.2)) :
    γ = δ ∧ x = y := by
  have hm : ∀ γ : G, ∀ {x}, x ∈ pre' ++ M₁ :: M₂ :: M₃ :: post' → (γ * x.1, x.2) ∈ list' (tr γ) :=
    fun γ x hx => h.list_tr' γ ▸ List.mem_map_of_mem (f := fun L : G × T'.Tet => (γ * L.1, L.2)) hx
  obtain rfl : γ = δ := h.injective
    (h.filled'.index_eq h.shape (hm γ hx) (he.symm ▸ hm δ hy :))
  exact ⟨rfl, Prod.ext (mul_left_cancel (congrArg Prod.fst he :)) (congrArg Prod.snd he :)⟩

/-- A pair outside the pentagon is a pair of members of the whole lists. -/
theorem mem_of_mem_rest {x : (G × T.Tet) × (G × T'.Tet)}
    (hx : x ∈ pre.zip pre' ++ post.zip post') :
    x.1 ∈ pre ++ L₁ :: L₂ :: post ∧ x.2 ∈ pre' ++ M₁ :: M₂ :: M₃ :: post' ∧
      tetVerts D.liftVert x.1 = tetVerts D'.liftVert x.2 := by
  have key : ∀ {A : List (G × T.Tet)} {B : List (G × T'.Tet)},
      A.map (tetVerts D.liftVert) = B.map (tetVerts D'.liftVert) → ∀ y ∈ A.zip B,
        y.1 ∈ A ∧ y.2 ∈ B ∧ tetVerts D.liftVert y.1 = tetVerts D'.liftVert y.2 := by
    intro A B he y hy
    refine ⟨(List.of_mem_zip hy).1, (List.of_mem_zip hy).2, ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_zip, lt_min_iff] at hj
    rw [List.getElem_zip]
    exact (List.getElem_map _).symm.trans
      ((List.getElem_of_eq he (i := j) (by simpa using hj.1)).trans (List.getElem_map _))
  obtain hx | hx := List.mem_append.1 hx
  · obtain ⟨h1, h2, h3⟩ := key h.pre_eq x hx
    exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := key h.post_eq x hx
    exact ⟨List.mem_append_right _ (by simp [h1]), List.mem_append_right _ (by simp [h2]), h3⟩

/-- The pentagon members are not among the others. -/
theorem notMem_rest {x : (G × T.Tet) × (G × T'.Tet)}
    (hx : x ∈ pre.zip pre' ++ post.zip post') : x.1 ∉ [L₁, L₂] ∧ x.2 ∉ [M₁, M₂, M₃] := by
  obtain ⟨hn, hn'⟩ := h.nodup_list
  obtain hx | hx := List.mem_append.1 hx <;> obtain ⟨h1, h2⟩ := List.of_mem_zip hx
  · exact ⟨fun hm => List.disjoint_of_nodup_append hn h1 (by simp at hm ⊢; tauto),
      fun hm => List.disjoint_of_nodup_append hn' h2 (by simp at hm ⊢; tauto)⟩
  · have hd := List.disjoint_of_nodup_append (l₁ := [L₁, L₂]) (l₂ := post)
      (List.Nodup.of_append_right hn)
    have hd' := List.disjoint_of_nodup_append (l₁ := [M₁, M₂, M₃]) (l₂ := post')
      (List.Nodup.of_append_right hn')
    exact ⟨fun hm => hd hm h1, fun hm => hd' hm h2⟩

/-- Kept tetrahedra are none of the translates of the five. -/
theorem keep_ne {L : G × T.Tet} {L' : G × T'.Tet} (hk : h.Keep L L') (γ : G) :
    (∀ x ∈ [L₁, L₂], L ≠ (γ * x.1, x.2)) ∧ ∀ y ∈ [M₁, M₂, M₃], L' ≠ (γ * y.1, y.2) := by
  have hw : ∀ x ∈ [L₁, L₂], x ∈ pre ++ L₁ :: L₂ :: post := fun x hx => by
    simp at hx ⊢; tauto
  have hw' : ∀ y ∈ [M₁, M₂, M₃], y ∈ pre' ++ M₁ :: M₂ :: M₃ :: post' := fun y hy => by
    simp at hy ⊢; tauto
  have hm' : ∀ y ∈ [M₁, M₂, M₃], (γ * y.1, y.2) ∈ list' (tr γ) := fun y hy =>
    h.list_tr' γ ▸ List.mem_map_of_mem (f := fun L : G × T'.Tet => (γ * L.1, L.2)) (hw' y hy)
  obtain ⟨Q, hQ, hQ', -⟩ | ⟨i, hi, hz⟩ | ⟨δ, x, hx, rfl, rfl⟩ := hk
  · exact ⟨fun x hx e => h.filled.list_not_solid _ _ (h.mem_tr (hw x hx)) Q (e ▸ hQ),
      fun y hy e => h.filled'.list_not_solid _ _ (hm' y hy) Q (e ▸ hQ')⟩
  · obtain ⟨h1, h2⟩ := List.of_mem_zip hz
    exact ⟨fun x hx e =>
        hi ⟨γ, (h.filled.index_eq h.shape (e ▸ h1) (h.mem_tr (hw x hx))).symm⟩,
      fun y hy e => hi ⟨γ, (h.filled'.index_eq h.shape (e ▸ h2) (hm' y hy)).symm⟩⟩
  · obtain ⟨h1, h2, -⟩ := h.mem_of_mem_rest hx
    exact ⟨fun y hy e => (h.notMem_rest hx).1 ((h.eq_of_mul_eq h1 (hw y hy) e).2 ▸ hy),
      fun y hy e => (h.notMem_rest hx).2 ((h.eq_of_mul_eq' h2 (hw' y hy) e).2 ▸ hy)⟩

/-- Kept tetrahedra have the same vertices. -/
theorem tetVerts_eq {L : G × T.Tet} {L' : G × T'.Tet} (hk : h.Keep L L') :
    tetVerts D.liftVert L = tetVerts D'.liftVert L' := by
  obtain ⟨Q, -, -, hv⟩ | ⟨i, hi, hz⟩ | ⟨γ, x, hx, rfl, rfl⟩ := hk
  · exact hv
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hz
    rw [List.getElem_zip, Prod.mk.injEq] at hje
    rw [List.length_zip, lt_min_iff] at hj
    obtain ⟨rfl, rfl⟩ := hje
    exact (List.getElem_map _).symm.trans
      ((List.getElem_of_eq (h.same i hi) (i := j) (by simpa using hj.1)).trans (List.getElem_map _))
  · rw [tetVerts_mul, tetVerts_mul, (h.mem_of_mem_rest hx).2.2]

/-- A tetrahedron corresponds to one at most. -/
theorem keep_right_unique (L : G × T.Tet) (L' L'' : G × T'.Tet) (hk : h.Keep L L')
    (hk' : h.Keep L L'') : L' = L'' := by
  have hz : ∀ {α β : Type _} {A : List α} {B : List β} {x : α} {y z : β}, A.Nodup →
      (x, y) ∈ A.zip B → (x, z) ∈ A.zip B → y = z := by
    intro α β A B x y z hA hy hz
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hy
    obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hz
    rw [List.getElem_zip, Prod.mk.injEq] at hje hme
    obtain rfl := hA.getElem_inj_iff.1 (hje.1.trans hme.1.symm)
    exact hje.2.symm.trans hme.2
  obtain ⟨Q, hQ, hQ', hv⟩ | ⟨i, hi, hz₁⟩ | ⟨γ, x, hx, hL, rfl⟩ := hk <;>
    obtain ⟨R, hR, hR', hv'⟩ | ⟨j, hj, hz₂⟩ | ⟨δ, y, hy, hL', rfl⟩ := hk'
  · obtain rfl := h.filled.solid_unique Q R L hQ hR
    exact h.filled'.solid_injOn Q hQ' hR' (hv.symm.trans hv')
  · exact absurd hQ (h.filled.list_not_solid j L (List.of_mem_zip hz₂).1 Q)
  · exact absurd hQ (h.filled.list_not_solid _ L (hL' ▸ h.mem_tr (h.mem_of_mem_rest hy).1) Q)
  · exact absurd hR (h.filled.list_not_solid i L (List.of_mem_zip hz₁).1 R)
  · obtain rfl := h.filled.index_eq h.shape (List.of_mem_zip hz₁).1 (List.of_mem_zip hz₂).1
    exact hz (h.filled.nodup i) hz₁ hz₂
  · exact absurd ⟨δ, (h.filled.index_eq h.shape (List.of_mem_zip hz₁).1
      (hL' ▸ h.mem_tr (h.mem_of_mem_rest hy).1)).symm⟩ hi
  · exact absurd hR (h.filled.list_not_solid _ L (hL ▸ h.mem_tr (h.mem_of_mem_rest hx).1) R)
  · exact absurd ⟨γ, (h.filled.index_eq h.shape (List.of_mem_zip hz₂).1
      (hL ▸ h.mem_tr (h.mem_of_mem_rest hx).1)).symm⟩ hj
  · obtain ⟨rfl, hxy⟩ :=
      h.eq_of_mul_eq (h.mem_of_mem_rest hx).1 (h.mem_of_mem_rest hy).1 (hL.symm.trans hL')
    have hn : (pre ++ post).Nodup := h.nodup_list.1.sublist
      (List.Sublist.append_left (by simp) pre)
    rw [← List.zip_append h.length_eq.1] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain rfl : x1 = y1 := hxy
    rw [hz hn hx hy]

/-- A tetrahedron outside the five corresponds to one. -/
theorem exists_keep (L : G × T.Tet) (hL : ∀ γ : G, ∀ x ∈ [L₁, L₂], L ≠ (γ * x.1, x.2)) :
    ∃ L', h.Keep L L' := by
  obtain ⟨Q, hQ⟩ | ⟨i, hi⟩ := h.filled.cover L
  · obtain ⟨L', hL', hv⟩ : tetVerts D.liftVert L ∈ tetVerts D'.liftVert '' solid' Q :=
      h.solid_eq Q ▸ Set.mem_image_of_mem _ hQ
    exact ⟨L', .inl ⟨Q, hQ, hL', hv.symm⟩⟩
  by_cases hr : i ∈ Set.range tr
  swap
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hlen : (list i).length = (list' i).length := by
      simpa using congrArg List.length (h.same i hr)
    exact ⟨(list' i)[j]'(hlen ▸ hj),
      .inr (.inl ⟨i, hr, List.mem_iff_getElem.2 ⟨j, by simp [hj, ← hlen], by simp⟩⟩)⟩
  obtain ⟨γ, rfl⟩ := hr
  rw [h.list_tr γ] at hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  have hx' : x ∈ pre ++ post := by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | rfl | rfl | hx
    exacts [.inl hx, absurd rfl (hL γ x (by simp)), absurd rfl (hL γ x (by simp)), .inr hx]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
  have hj' : j < (pre' ++ post').length := by
    simpa [h.length_eq.1, h.length_eq.2] using hj
  refine ⟨(γ * (pre' ++ post')[j].1, (pre' ++ post')[j].2),
    .inr (.inr ⟨γ, ((pre ++ post)[j], (pre' ++ post')[j]), ?_, rfl, rfl⟩)⟩
  rw [← List.zip_append h.length_eq.1]
  exact List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; exact lt_min hj hj', by simp⟩

/-- The lists at a translate of the face cut into the three segments, each between fronts with the
same triangulations in both fillings. -/
theorem exists_segments (γ : G) : ∃ (e' : ℕ → P) (n : ℕ) (t₀ t₁ t₂ : PolygonTree)
    (Y : Set ((G × T.Tet) × Fin 4)) (Y' : Set ((G × T'.Tet) × Fin 4))
    (Z₁ Z₂ : Set ((G × T.Tet) × Fin 4)) (Z₁' Z₂' : Set ((G × T'.Tet) × Fin 4))
    (B₁ B₂ : Set (G × T.Tet)) (B₁' B₂' : Set (G × T'.Tet)) (X : Triangles P),
    Set.InjOn e' (Set.Iic n) ∧ 0 + t₀.leaves ≤ n ∧ 0 + t₁.leaves ≤ n ∧ 0 + t₂.leaves ≤ n ∧
    (IsFront D.liftVert D.liftNb (K.face (tr γ)) (solid (K.fst (tr γ)))
        (sidesOn D.liftVert (solid (K.fst (tr γ))) (K.face (tr γ))) (t₀.tris e' 0) ∧
      IsFront D'.liftVert D'.liftNb (K.face (tr γ)) (solid' (K.fst (tr γ)))
        (sidesOn D'.liftVert (solid' (K.fst (tr γ))) (K.face (tr γ))) (t₀.tris e' 0)) ∧
    (IsFront D.liftVert D.liftNb (K.face (tr γ)) B₁ Z₁ (t₁.tris e' 0) ∧
      IsFront D'.liftVert D'.liftNb (K.face (tr γ)) B₁' Z₁' (t₁.tris e' 0)) ∧
    (IsFront D.liftVert D.liftNb (K.face (tr γ)) B₂ Z₂ (t₂.tris e' 0) ∧
      IsFront D'.liftVert D'.liftNb (K.face (tr γ)) B₂' Z₂' (t₂.tris e' 0)) ∧
    (IsLaid D.liftVert D.liftNb (K.face (tr γ))
        (sidesOn D.liftVert (solid (K.fst (tr γ))) (K.face (tr γ)))
        (pre.map fun L => (γ * L.1, L.2)) Z₁ ∧
      IsLaid D'.liftVert D'.liftNb (K.face (tr γ))
        (sidesOn D'.liftVert (solid' (K.fst (tr γ))) (K.face (tr γ)))
        (pre'.map fun L => (γ * L.1, L.2)) Z₁') ∧
    (IsLaid D.liftVert D.liftNb (K.face (tr γ)) Z₁
        ([L₁, L₂].map fun L => (γ * L.1, L.2)) Z₂ ∧
      IsLaid D'.liftVert D'.liftNb (K.face (tr γ)) Z₁'
        ([M₁, M₂, M₃].map fun L => (γ * L.1, L.2)) Z₂') ∧
    (IsLaid D.liftVert D.liftNb (K.face (tr γ)) Z₂ (post.map fun L => (γ * L.1, L.2)) Y ∧
      IsLaid D'.liftVert D'.liftNb (K.face (tr γ)) Z₂' (post'.map fun L => (γ * L.1, L.2)) Y') ∧
    ((∀ y ∈ Y, (D.liftNb y).1 ∈ solid (K.snd (tr γ)) ∧ sideVerts D.liftVert y ⊆ K.face (tr γ)) ∧
      (∀ y ∈ Y', (D'.liftNb y).1 ∈ solid' (K.snd (tr γ))) ∧
      (∀ s ∈ sidesOn D.liftVert (solid (K.snd (tr γ))) (K.face (tr γ)), D.liftNb s ∈ Y) ∧
      ∀ s ∈ sidesOn D'.liftVert (solid' (K.snd (tr γ))) (K.face (tr γ)), D'.liftNb s ∈ Y') ∧
    Disjoint X (fan (γ • a) (γ • b) (γ • c) (γ • d) (γ • e) ∪
        fan (γ • d) (γ • e) (γ • a) (γ • b) (γ • c) ∪ fan (γ • b) (γ • c) (γ • d) (γ • e) (γ • a) ∪
        fan (γ • c) (γ • d) (γ • e) (γ • a) (γ • b) ∪
        fan (γ • e) (γ • a) (γ • b) (γ • c) (γ • d)) ∧
    t₁.tris e' 0 = fan (γ • a) (γ • b) (γ • c) (γ • d) (γ • e) ∪ X := by
  obtain ⟨e', n, t, u, he, ht, hu, hX, hU, hX', hU'⟩ :=
    h.filled.exists_fronts h.filled' h.solid_eq (tr γ)
  obtain ⟨Y, hl, hcap, hfin⟩ := h.filled.exists_finish (tr γ)
  obtain ⟨Y', hl', hcap', hfin'⟩ := h.filled'.exists_finish (tr γ)
  rw [h.list_tr γ, List.map_append, show (L₁ :: L₂ :: post) = [L₁, L₂] ++ post from rfl,
    List.map_append, IsLaid.append_iff] at hl
  rw [h.list_tr' γ, List.map_append,
    show (M₁ :: M₂ :: M₃ :: post') = [M₁, M₂, M₃] ++ post' from rfl, List.map_append,
    IsLaid.append_iff] at hl'
  obtain ⟨Z₁, l0, l12⟩ := hl
  obtain ⟨Z₁', l0', l12'⟩ := hl'
  obtain ⟨Z₂, l1, l2⟩ := IsLaid.append_iff.1 l12
  obtain ⟨Z₂', l1', l2'⟩ := IsLaid.append_iff.1 l12'
  have hP := h.filled.pairing
  have hP' := h.filled'.pairing
  have ht0 : 0 + t.leaves ≤ n := by omega
  obtain ⟨-, -, -, t₁, ht₁, hlast, hZ₁⟩ := l0.exists_front hP he ht0 hX
  obtain ⟨-, -, -, t₁', ht₁', hlast', hZ₁'⟩ := l0'.exists_front hP' he ht0 hX'
  rw [← (h.map_verts_mul γ).1, hlast, Option.some.injEq] at hlast'
  rw [← hlast'] at hZ₁'
  have ht1 : 0 + t₁.leaves ≤ n := by omega
  obtain ⟨-, -, -, t₂, ht₂, -, hZ₂⟩ := l1.exists_front hP he ht1 hZ₁
  obtain ⟨-, -, -, t₂', ht₂', -, hZ₂'⟩ := l1'.exists_front hP' he ht1 hZ₁'
  have ht2 : 0 + t₂.leaves ≤ n := by omega
  obtain ⟨-, -, -, w, -, hw, hY⟩ := l2.exists_front hP he ht2 hZ₂
  obtain ⟨-, -, -, w', -, hw', hY'⟩ := l2'.exists_front hP' he (by omega) hZ₂'
  have hYF : ∀ y ∈ Y, sideVerts D.liftVert y ⊆ K.face (tr γ) := fun y hy => by
    obtain hy' | hy' := (IsLaid.append_iff.2 ⟨Z₁, l0, l12⟩).mem_start_or_mem y hy
    exacts [hy'.2, (image_subset_image (erase_subset _ _)).trans
      ((IsLaid.append_iff.2 ⟨Z₁, l0, l12⟩).tetVerts_subset _ hy')]
  have hYF' : ∀ y ∈ Y', sideVerts D'.liftVert y ⊆ K.face (tr γ) := fun y hy => by
    obtain hy' | hy' := (IsLaid.append_iff.2 ⟨Z₁', l0', l12'⟩).mem_start_or_mem y hy
    exacts [hy'.2, (image_subset_image (erase_subset _ _)).trans
      ((IsLaid.append_iff.2 ⟨Z₁', l0', l12'⟩).tetVerts_subset _ hy')]
  have hend : w.tris e' 0 = u.tris e' 0 := by
    rw [← coe_inj, ← hY.image_eq, ← hU.image_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨D.liftNb y, ⟨hcap y hy, (hP.verts_nb y).trans_subset (hYF y hy)⟩, hP.verts_nb y⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨D.liftNb s, hfin s hs, hP.verts_nb s⟩
  have hend' : w'.tris e' 0 = u.tris e' 0 := by
    rw [← coe_inj, ← hY'.image_eq, ← hU'.image_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨D'.liftNb y, ⟨hcap' y hy, (hP'.verts_nb y).trans_subset (hYF' y hy)⟩, hP'.verts_nb y⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨D'.liftNb s, hfin' s hs, hP'.verts_nb s⟩
  have e2 : t₂'.tris e' 0 = t₂.tris e' 0 := by
    refine eq_of_getLast?_layerSeq_eq
      (l := (post.map fun L => (γ * L.1, L.2)).map (tetVerts D.liftVert)) ?_
    rw [hw, hend, (h.map_verts_mul γ).2, hw', hend']
  rw [e2] at hZ₂'
  obtain ⟨X, hdis, hA⟩ := h.start γ (t.tris e' 0) hX.image_eq.symm
  rw [hlast, Option.some.injEq] at hA
  exact ⟨e', n, t, t₁, t₂, Y, Y', Z₁, Z₂, Z₁', Z₂', _, _, _, _, X, he, ht0, ht1, ht2, ⟨hX, hX'⟩,
    ⟨hZ₁, hZ₁'⟩, ⟨hZ₂, hZ₂'⟩, ⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩,
    ⟨fun y hy => ⟨hcap y hy, hYF y hy⟩, hcap', hfin, hfin'⟩, hdis, hA⟩

/-- **The two lists at a translate of the face are matched.** Relations of the members before and
after the pentagon are given or pass to neighbours with the same vertices; those of the five may
use that the neighbours under the first members are related. -/
theorem exists_matched (γ : G) (R : G × T.Tet → G × T'.Tet → Prop)
    (hR : ∀ Q, ∀ L ∈ solid Q, ∀ L' ∈ solid' Q,
      tetVerts D.liftVert L = tetVerts D'.liftVert L' → R L L')
    (hzip : (∀ x ∈ pre.zip pre' ++ post.zip post', R (γ * x.1.1, x.1.2) (γ * x.2.1, x.2.2)) ∨
      ∀ s s', R s.1 s'.1 → sideVerts D.liftVert s = sideVerts D'.liftVert s' →
        tetVerts D.liftVert (D.liftNb s).1 = tetVerts D'.liftVert (D'.liftNb s').1 →
          R (D.liftNb s).1 (D'.liftNb s').1)
    (hmid : (∀ i j, sideVerts D.liftVert ((γ * L₁.1, L₁.2), i) =
        sideVerts D'.liftVert ((γ * M₁.1, M₁.2), j) →
          R (D.liftNb ((γ * L₁.1, L₁.2), i)).1 (D'.liftNb ((γ * M₁.1, M₁.2), j)).1) →
      ∀ x ∈ [L₁, L₂], ∀ y ∈ [M₁, M₂, M₃], R (γ * x.1, x.2) (γ * y.1, y.2)) :
    (∀ s ∈ sidesOn D.liftVert (solid (K.fst (tr γ))) (K.face (tr γ)),
      ∀ s' ∈ sidesOn D'.liftVert (solid' (K.fst (tr γ))) (K.face (tr γ)),
        sideVerts D.liftVert s = sideVerts D'.liftVert s' →
          R (D.liftNb s).1 (D'.liftNb s').1) ∧
    (∀ s ∈ sidesOn D.liftVert (solid (K.snd (tr γ))) (K.face (tr γ)),
      ∀ s' ∈ sidesOn D'.liftVert (solid' (K.snd (tr γ))) (K.face (tr γ)),
        sideVerts D.liftVert s = sideVerts D'.liftVert s' →
          R (D.liftNb s).1 (D'.liftNb s').1) ∧
    (∀ x ∈ pre.zip pre' ++ post.zip post', R (γ * x.1.1, x.1.2) (γ * x.2.1, x.2.2)) ∧
    (∀ L L', ((∃ x ∈ pre.zip pre' ++ post.zip post',
          L = (γ * x.1.1, x.1.2) ∧ L' = (γ * x.2.1, x.2.2)) ∨
        ∃ x ∈ [L₁, L₂], ∃ y ∈ [M₁, M₂, M₃], L = (γ * x.1, x.2) ∧ L' = (γ * y.1, y.2)) →
      ∀ i j, sideVerts D.liftVert (L, i) = sideVerts D'.liftVert (L', j) →
        R (D.liftNb (L, i)).1 (D'.liftNb (L', j)).1) := by
  obtain ⟨e', n, t₀, t₁, t₂, Y, Y', Z₁, Z₂, Z₁', Z₂', B₁, B₂, B₁', B₂', X, he, ht0, ht1, ht2,
    ⟨hX, hX'⟩, ⟨hZ₁, hZ₁'⟩, ⟨hZ₂, hZ₂'⟩, ⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩,
    ⟨hcap, hcap', hfin, hfin'⟩, hdis, hA⟩ := h.exists_segments γ
  obtain ⟨hpre, hpost⟩ := h.map_verts_mul γ
  have hP := h.filled.pairing
  have hP' := h.filled'.pairing
  have hzipmap : ∀ {A : List (G × T.Tet)} {B : List (G × T'.Tet)} {p},
      p ∈ (A.map fun L => (γ * L.1, L.2)).zip (B.map fun L => (γ * L.1, L.2)) ↔
        ∃ x ∈ A.zip B, ((γ * x.1.1, x.1.2), (γ * x.2.1, x.2.2)) = p := by
    intro A B p
    rw [List.zip_map, List.mem_map]
    rfl
  have h0 : ∀ s ∈ sidesOn D.liftVert (solid (K.fst (tr γ))) (K.face (tr γ)),
      ∀ s' ∈ sidesOn D'.liftVert (solid' (K.fst (tr γ))) (K.face (tr γ)),
        sideVerts D.liftVert s = sideVerts D'.liftVert s' → R s.1 s'.1 :=
    fun s hs s' hs' heq => hR _ _ hs.1 _ hs'.1
      (h.filled.tetVerts_eq_of_front h.filled' h.solid_eq hX' hs hs' heq)
  have r0 : ∀ p ∈ (pre.map fun L => (γ * L.1, L.2)).zip (pre'.map fun L => (γ * L.1, L.2)),
      R p.1 p.2 := hzip.elim
    (fun hz p hp => by
      obtain ⟨x, hx, rfl⟩ := hzipmap.1 hp
      exact hz x (List.mem_append_left _ hx))
    (l0.zip_related hP hP' l0' he ht0 hX hX' R hpre h0)
  have m0 := l0.isMatched hP hP' l0' he ht0 hX hX' h0 hpre r0
  have rmid : ∀ x ∈ [L₁, L₂], ∀ y ∈ [M₁, M₂, M₃], R (γ * x.1, x.2) (γ * y.1, y.2) := by
    refine hmid fun i j heq => ?_
    have hT : sideVerts D.liftVert ((γ * L₁.1, L₁.2), i) ∈ t₁.tris e' 0 := by
      have h1 : sideVerts D.liftVert ((γ * L₁.1, L₁.2), i) ⊆
          ({γ • a, γ • b, γ • c, γ • d} : Finset P) ∩ {γ • a, γ • c, γ • d, γ • e} := by
        have hv := h.verts
        have hv' := h.verts'
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hv hv'
        refine subset_inter ((image_subset_image (erase_subset _ _)).trans_eq ?_)
          (heq ▸ (image_subset_image (erase_subset _ _)).trans_eq ?_)
        · exact (tetVerts_mul γ L₁).trans (by simp [hv.1, image_insert])
        · exact (tetVerts_mul γ M₁).trans (by simp [hv'.1, image_insert])
      have h3 : sideVerts D.liftVert ((γ * L₁.1, L₁.2), i) = {γ • a, γ • c, γ • d} := by
        have hn := injective_fivePoints (h.nodup.map (MulAction.injective γ) :)
        refine eq_of_subset_of_card_le (h1.trans fun x hx => ?_) ?_
        · simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          have hbe : γ • b ≠ γ • e := hn.ne (show (1 : Fin 5) ≠ 4 by decide)
          rcases hx.1 with h | h | h | h <;> simp [h] at hx ⊢
          rcases hx with h' | h' | h' | h'
          exacts [.inl h', .inr (.inl h'), .inr (.inr h'), absurd (h' ▸ rfl) hbe]
        · rw [card_sideVerts (hP.injective _)]
          exact Finset.card_le_three
      rw [h3, hA]
      simp [fan]
    rcases hl : l1 with _ | ⟨hs, hs', haa, hLF, -⟩
    rcases hl' : l1' with _ | ⟨hc, hc', hcc, hMF, -⟩
    have hflip : ∀ s ∈ t₁.tris e' 0, ∀ u ∈ t₁.tris e' 0, s ≠ u → 2 ≤ #(s ∩ u) →
        IsFlip (t₁.tris e' 0) (flipPair (t₁.tris e' 0) s u) := fun s hs u hu hne hc => by
      obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht1 hs hu hne hc
      exact htt ▸ hr.isFlip he ht1
    refine m0.last _ ?_ _ ?_ (by rw [hP.verts_nb, hP'.verts_nb, heq])
    · obtain rfl | rfl := hZ₁.eq_or_eq hP haa hs hs' hLF hflip hT <;> assumption
    · obtain rfl | rfl := hZ₁'.eq_or_eq hP' hcc hc hc' hMF hflip (heq ▸ hT) <;> assumption
  have m1 : IsMatched D.liftVert D.liftNb D'.liftVert D'.liftNb R
      (fun L L' => L ∈ [L₁, L₂].map (fun L => (γ * L.1, L.2)) ∧
        L' ∈ [M₁, M₂, M₃].map fun L => (γ * L.1, L.2)) Z₁ Z₂ Z₁' Z₂' := by
    obtain ⟨hsync, honce⟩ := sync_of_pentagon (vert := D.liftVert) (vert' := D'.liftVert)
      (h.nodup.map (MulAction.injective γ) :) hdis (l := [L₁, L₂].map fun L => (γ * L.1, L.2))
      (l' := [M₁, M₂, M₃].map fun L => (γ * L.1, L.2))
      (by
        have := congrArg (List.map (Finset.image (γ • ·))) h.verts
        simpa only [List.map_cons, List.map_nil, tetVerts_mul, image_insert, image_singleton]
          using this)
      (by
        have := congrArg (List.map (Finset.image (γ • ·))) h.verts'
        simpa only [List.map_cons, List.map_nil, tetVerts_mul, image_insert, image_singleton]
          using this)
    refine l1.isMatched_of_once hP hP' l1' he ht1 hZ₁ hZ₁' m0.last (fun L hL L' hL' => ?_)
      (fun U hU => hsync U (hA ▸ hU) ?_) honce
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hL
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hL'
      exact rmid x hx y hy
    · rw [← mem_coe, ← hZ₁.image_eq] at hU
      obtain ⟨s, -, rfl⟩ := hU
      exact card_sideVerts (hP.injective _)
  have r2 : ∀ p ∈ (post.map fun L => (γ * L.1, L.2)).zip (post'.map fun L => (γ * L.1, L.2)),
      R p.1 p.2 := hzip.elim
    (fun hz p hp => by
      obtain ⟨x, hx, rfl⟩ := hzipmap.1 hp
      exact hz x (List.mem_append_right _ hx))
    (l2.zip_related hP hP' l2' he ht2 hZ₂ hZ₂' R hpost m1.last)
  have m2 := l2.isMatched hP hP' l2' he ht2 hZ₂ hZ₂' m1.last hpost r2
  obtain ⟨c1, c2, c3⟩ := h.filled.related_of_isMatched h.filled' h.solid_eq (tr γ) hcap hcap' hfin
    hfin' hR ((m0.trans m1).trans m2)
  refine ⟨c1, c2, fun x hx => ?_, fun L L' hQ i j heq => c3 L L' ?_ i j heq⟩
  · obtain hx | hx := List.mem_append.1 hx
    exacts [r0 (_, _) (hzipmap.2 ⟨x, hx, rfl⟩), r2 (_, _) (hzipmap.2 ⟨x, hx, rfl⟩)]
  · obtain ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, y, hy, rfl, rfl⟩ := hQ
    · obtain hx | hx := List.mem_append.1 hx
      exacts [.inl (.inl (hzipmap.2 ⟨x, hx, rfl⟩)), .inr (hzipmap.2 ⟨x, hx, rfl⟩)]
    · exact .inl (.inr ⟨List.mem_map.2 ⟨x, hx, rfl⟩, List.mem_map.2 ⟨y, hy, rfl⟩⟩)

/-- A tetrahedron corresponds to one of the first development at most. -/
theorem keep_left_unique (L L' : G × T.Tet) (L'' : G × T'.Tet) (hk : h.Keep L L'')
    (hk' : h.Keep L' L'') : L = L' := by
  have hz : ∀ {α β : Type _} {A : List α} {B : List β} {x y : α} {z : β}, B.Nodup →
      (x, z) ∈ A.zip B → (y, z) ∈ A.zip B → x = y := by
    intro α β A B x y z hB hx hy
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hy
    rw [List.getElem_zip, Prod.mk.injEq] at hje hme
    obtain rfl := hB.getElem_inj_iff.1 (hje.2.trans hme.2.symm)
    exact hje.1.symm.trans hme.1
  have hm : ∀ (γ : G) {x}, x ∈ pre.zip pre' ++ post.zip post' →
      (γ * x.2.1, x.2.2) ∈ list' (tr γ) := fun γ x hx => h.list_tr' γ ▸
    List.mem_map_of_mem (f := fun L : G × T'.Tet => (γ * L.1, L.2)) (h.mem_of_mem_rest hx).2.1
  obtain ⟨Q, hQ, hQ', hv⟩ | ⟨i, hi, hz₁⟩ | ⟨γ, x, hx, rfl, hL⟩ := hk <;>
    obtain ⟨R, hR, hR', hv'⟩ | ⟨j, hj, hz₂⟩ | ⟨δ, y, hy, rfl, hL'⟩ := hk'
  · obtain rfl := h.filled'.solid_unique Q R _ hQ' hR'
    exact h.filled.solid_injOn Q hQ hR (hv.trans hv'.symm)
  · exact absurd hQ' (h.filled'.list_not_solid j _ (List.of_mem_zip hz₂).2 Q)
  · exact absurd hQ' (h.filled'.list_not_solid _ _ (hL' ▸ hm δ hy) Q)
  · exact absurd hR' (h.filled'.list_not_solid i _ (List.of_mem_zip hz₁).2 R)
  · obtain rfl := h.filled'.index_eq h.shape (List.of_mem_zip hz₁).2 (List.of_mem_zip hz₂).2
    exact hz (h.filled'.nodup i) hz₁ hz₂
  · exact absurd ⟨δ, (h.filled'.index_eq h.shape (List.of_mem_zip hz₁).2 (hL' ▸ hm δ hy)).symm⟩ hi
  · exact absurd hR' (h.filled'.list_not_solid _ _ (hL ▸ hm γ hx) R)
  · exact absurd ⟨γ, (h.filled'.index_eq h.shape (List.of_mem_zip hz₂).2 (hL ▸ hm γ hx)).symm⟩ hj
  · obtain ⟨rfl, hxy⟩ :=
      h.eq_of_mul_eq' (h.mem_of_mem_rest hx).2.1 (h.mem_of_mem_rest hy).2.1 (hL.symm.trans hL')
    have hn : (pre' ++ post').Nodup := h.nodup_list.2.sublist
      (List.Sublist.append_left (List.sublist_append_right [M₁, M₂, M₃] post') pre')
    rw [← List.zip_append h.length_eq.1] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain rfl : x2 = y2 := hxy
    rw [hz hn hx hy]

/-- A tetrahedron of the second development outside the five corresponds to one. -/
theorem exists_keep' (L' : G × T'.Tet)
    (hL : ∀ γ : G, ∀ y ∈ [M₁, M₂, M₃], L' ≠ (γ * y.1, y.2)) : ∃ L, h.Keep L L' := by
  obtain ⟨Q, hQ⟩ | ⟨i, hi⟩ := h.filled'.cover L'
  · obtain ⟨L, hL', hv⟩ : tetVerts D'.liftVert L' ∈ tetVerts D.liftVert '' solid Q :=
      (h.solid_eq Q).symm ▸ Set.mem_image_of_mem _ hQ
    exact ⟨L, .inl ⟨Q, hL', hQ, hv⟩⟩
  by_cases hr : i ∈ Set.range tr
  swap
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hlen : (list i).length = (list' i).length := by
      simpa using congrArg List.length (h.same i hr)
    exact ⟨(list i)[j]'(hlen.symm ▸ hj),
      .inr (.inl ⟨i, hr, List.mem_iff_getElem.2 ⟨j, by simp [hj, hlen], by simp⟩⟩)⟩
  obtain ⟨γ, rfl⟩ := hr
  rw [h.list_tr' γ] at hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  have hx' : x ∈ pre' ++ post' := by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | rfl | rfl | rfl | hx
    exacts [.inl hx, absurd rfl (hL γ x (by simp)), absurd rfl (hL γ x (by simp)),
      absurd rfl (hL γ x (by simp)), .inr hx]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
  have hj' : j < (pre ++ post).length := by
    simpa [h.length_eq.1, h.length_eq.2] using hj
  refine ⟨(γ * (pre ++ post)[j].1, (pre ++ post)[j].2),
    .inr (.inr ⟨γ, ((pre ++ post)[j], (pre' ++ post')[j]), ?_, rfl, rfl⟩)⟩
  rw [← List.zip_append h.length_eq.1]
  exact List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; exact lt_min hj' hj, by simp⟩

/-- **Related tetrahedra have related neighbours.** -/
theorem related_nb (s : (G × T.Tet) × Fin 4) (s' : (G × T'.Tet) × Fin 4) (hr : h.Rel s.1 s'.1)
    (he : sideVerts D.liftVert s = sideVerts D'.liftVert s') :
    h.Rel (D.liftNb s).1 (D'.liftNb s').1 := by
  have hR : ∀ Q, ∀ L ∈ solid Q, ∀ L' ∈ solid' Q,
      tetVerts D.liftVert L = tetVerts D'.liftVert L' → h.Rel L L' :=
    fun Q L hL L' hL' hv => .inl (.inl ⟨Q, hL, hL', hv⟩)
  have horb := fun γ => h.exists_matched γ h.Rel hR
    (.inl fun x hx => .inl (.inr (.inr ⟨γ, x, hx, rfl, rfl⟩)))
    fun _ x hx y hy => .inr ⟨γ, x, hx, y, hy, rfl, rfl⟩
  have hoff := fun i (hi : i ∉ Set.range tr) => h.filled.matched_face h.filled' h.solid_eq i
    (h.same i hi) h.Rel hR fun p hp => .inl (.inr (.inl ⟨i, hi, hp⟩))
  obtain (⟨Q, hQ, hQ', hv⟩ | ⟨i, hi, hz⟩ | ⟨γ, x, hx, e₁, e₂⟩) | ⟨γ, x, hx, y, hy, e₁, e₂⟩ := hr
  · refine h.filled.related_nb h.shape h.filled' h.solid_eq h.Rel hR ?_ ?_ hQ hQ' hv he
    all_goals
      intro i
      by_cases hi : i ∈ Set.range tr
    · obtain ⟨γ, rfl⟩ := hi
      exact (horb γ).1
    · exact (hoff i hi).1
    · obtain ⟨γ, rfl⟩ := hi
      exact (horb γ).2.1
    · exact (hoff i hi).2.1
  · exact (hoff i hi).2.2 _ _ hz _ _ he
  · exact (horb γ).2.2.2 s.1 s'.1 (.inl ⟨x, hx, e₁, e₂⟩) _ _ he
  · exact (horb γ).2.2.2 s.1 s'.1 (.inr ⟨x, hx, y, hy, e₁, e₂⟩) _ _ he

/-- A relation that holds at solid tetrahedra and passes to neighbours with the same vertices
holds at the members of the lists off the translates. -/
theorem forall_zip_off (R : G × T.Tet → G × T'.Tet → Prop)
    (hR : ∀ Q, ∀ L ∈ solid Q, ∀ L' ∈ solid' Q,
      tetVerts D.liftVert L = tetVerts D'.liftVert L' → R L L')
    (hpass : ∀ s s', R s.1 s'.1 → sideVerts D.liftVert s = sideVerts D'.liftVert s' →
      tetVerts D.liftVert (D.liftNb s).1 = tetVerts D'.liftVert (D'.liftNb s').1 →
        R (D.liftNb s).1 (D'.liftNb s').1)
    {i : κ} (hi : i ∉ Set.range tr) : ∀ p ∈ (list i).zip (list' i), R p.1 p.2 := by
  obtain ⟨e', n, t, u, he, ht, -, hX, -, hX', -⟩ :=
    h.filled.exists_fronts h.filled' h.solid_eq i
  obtain ⟨Y, hl, -⟩ := h.filled.laid i
  obtain ⟨Y', hl', -⟩ := h.filled'.laid i
  exact hl.zip_related h.filled.pairing h.filled'.pairing hl' he (by omega) hX hX' R (h.same i hi)
    (fun s hs s' hs' heq => hR _ _ hs.1 _ hs'.1
      (h.filled.tetVerts_eq_of_front h.filled' h.solid_eq hX' hs hs' heq)) hpass

/-- Translates of kept tetrahedra are kept. -/
theorem keep_mul (δ : G) (L : G × T.Tet) (L' : G × T'.Tet) (hk : h.Keep L L') :
    h.Keep (δ * L.1, L.2) (δ * L'.1, L'.2) := by
  have hsol : ∀ Q, ∀ L ∈ solid Q, ∀ L' ∈ solid' Q,
      tetVerts D.liftVert L = tetVerts D'.liftVert L' →
        h.Rel (δ * L.1, L.2) (δ * L'.1, L'.2) := fun Q L hL L' hL' hv =>
    .inl (.inl ⟨_, h.solid_mul δ Q L hL, h.solid_mul' δ Q L' hL',
      by rw [tetVerts_mul, tetVerts_mul, hv]⟩)
  obtain ⟨Q, hQ, hQ', hv⟩ | ⟨i, hi, hz⟩ | ⟨γ, x, hx, rfl, rfl⟩ := hk
  · exact .inl ⟨_, h.solid_mul δ Q L hQ, h.solid_mul' δ Q L' hQ',
      by rw [tetVerts_mul, tetVerts_mul, hv]⟩
  · obtain hk | ⟨γ, x, hx, -, -, e, -⟩ := h.forall_zip_off
      (fun L L' => h.Rel (δ * L.1, L.2) (δ * L'.1, L'.2)) hsol
      (fun s s' hr he _ => by
        have := h.related_nb ((δ * s.1.1, s.1.2), s.2) ((δ * s'.1.1, s'.1.2), s'.2) hr
          (by rw [sideVerts_mul, sideVerts_mul, he])
        rwa [D.liftNb_mul, D'.liftNb_mul] at this) hi (L, L') hz
    · exact hk
    · refine absurd ⟨δ⁻¹ * γ, ?_⟩ hi
      refine (h.filled.index_eq h.shape (List.of_mem_zip hz).1 ?_).symm
      have e' : L = ((δ⁻¹ * γ) * x.1, x.2) := by
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (by rw [mul_assoc, ← e.1, inv_mul_cancel_left]) e.2
      rw [e']
      refine h.mem_tr ?_
      simp at hx ⊢
      tauto
  · exact .inr (.inr ⟨δ * γ, x, hx, by simp only [mul_assoc], by simp only [mul_assoc]⟩)

/-- In a named pentagon, members are glued along their common triangles. -/
theorem fst_liftNb_eq {p : Fin 5 → P} (hp : Injective p) {new : Fin 3 → G × T'.Tet}
    (hmem : ∀ y, y ∈ [M₁, M₂, M₃] ↔ ∃ k, new k = y)
    (hold : ∀ j, tetVerts D.liftVert (![L₁, L₂] j) = univ.image (p ∘ (missedOld j).succAbove))
    (hnew : ∀ k, tetVerts D'.liftVert (new k) = univ.image (p ∘ (missedNew k).succAbove)) :
    (∀ i, D.liftVert L₁ i = p 0 → (D.liftNb (L₁, i)).1 = L₂) ∧
      ∀ k l, k ≠ l → ∀ i, D'.liftVert (new k) i = p (missedNew l) →
        (D'.liftNb (new k, i)).1 = new l := by
  obtain ⟨e', n, t₀, t₁, t₂, Y, Y', Z₁, Z₂, Z₁', Z₂', B₁, B₂, B₁', B₂', X, he, -, ht1, -, -,
    ⟨hZ₁, hZ₁'⟩, -, -, ⟨l1, l1'⟩, -, -, hdis, hA⟩ := h.exists_segments 1
  simp only [one_mul, List.map_id'] at l1 l1'
  simp only [one_smul] at hdis hA
  have hP := h.filled.pairing
  have hP' := h.filled'.pairing
  obtain ⟨hn, hn'⟩ := h.nodup_list
  have hn2 : [L₁, L₂].Nodup := by
    have := hn.of_append_right
    simp at this ⊢
    tauto
  have hn3 : [M₁, M₂, M₃].Nodup := by
    have := hn'.of_append_right
    simp at this ⊢
    tauto
  have himg : ∀ m : Fin 5, univ.image (p ∘ m.succAbove) = (univ.erase m).image p := fun m => by
    rw [← image_image, Fin.image_succAbove_univ, compl_singleton]
  refine ⟨fun i hi => ?_, fun k l hkl i hi => ?_⟩
  · have hv := h.verts
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
    have hsub : sideVerts D.liftVert (L₁, i) ⊆ tetVerts D.liftVert L₂ := by
      rw [sideVerts_eq_erase (hP.injective _), hi, show tetVerts D.liftVert L₁ = _ from hold 0,
        show tetVerts D.liftVert L₂ = _ from hold 1, himg, himg, ← image_erase hp]
      exact image_subset_image (by decide)
    refine l1.fst_nb_eq_of_pair hP he ht1 hZ₁ (by simp) (by simp) (by simp at hn2; exact hn2)
      hsub ?_ fun N hN _ => by simpa using hN
    rw [hA]
    exact notMem_fan_union h.nodup hdis (.inl (List.Sublist.refl _))
      (card_sideVerts (s := (L₁, i)) (hP.injective L₁))
      ((image_subset_image (erase_subset _ _)).trans_eq hv.1) (hsub.trans_eq hv.2)
  · have hmk : ∀ k, new k ∈ [M₁, M₂, M₃] := fun k => (hmem _).2 ⟨k, rfl⟩
    have hinj : Injective new := fun k k' e => by
      have := congrArg (tetVerts D'.liftVert) e
      rw [hnew, hnew, himg, himg] at this
      have hkk := Finset.erase_injOn univ (mem_univ _) (mem_univ _)
        (Finset.image_injective hp this)
      exact (show Injective missedNew by decide) hkk
    have hT : sideVerts D'.liftVert (new k, i) =
        ((univ.erase (missedNew k)).erase (missedNew l)).image p := by
      rw [sideVerts_eq_erase (hP'.injective _), hi, hnew, himg, ← image_erase hp]
    have hsub : sideVerts D'.liftVert (new k, i) ⊆ tetVerts D'.liftVert (new l) := by
      rw [hT, hnew, himg]
      exact image_subset_image (erase_right_comm.trans_subset (erase_subset _ _))
    refine l1'.fst_nb_eq_of_pair hP' he ht1 hZ₁' (hmk k) (hmk l) (hinj.ne hkl) hsub ?_
      fun N hN hNs => ?_
    · obtain ⟨Q, Q', hQ, hsub₁, hsub₂⟩ : ∃ Q Q', [Q, Q'].Sublist
          [({a, c, d, e} : Finset P), {a, b, c, e}, {b, c, d, e}] ∧
          sideVerts D'.liftVert (new k, i) ⊆ Q ∧ sideVerts D'.liftVert (new k, i) ⊆ Q' := by
        have hv := h.verts'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
        have h1 : sideVerts D'.liftVert (new k, i) ⊆ tetVerts D'.liftVert (new k) :=
          image_subset_image (erase_subset _ _)
        have hk := hmk k
        have hl := hmk l
        have hne := hinj.ne hkl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hl
        rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl <;>
          simp only [hk, hl, ne_eq, not_true_eq_false] at hne <;>
          simp only [hk, hl] at h1 hsub ⊢ <;> first
            | exact ⟨_, _, by simp, h1.trans_eq hv.1, hsub.trans_eq hv.2.1⟩
            | exact ⟨_, _, by simp, h1.trans_eq hv.1, hsub.trans_eq hv.2.2⟩
            | exact ⟨_, _, by simp, h1.trans_eq hv.2.1, hsub.trans_eq hv.2.2⟩
            | exact ⟨_, _, by simp, hsub.trans_eq hv.1, h1.trans_eq hv.2.1⟩
            | exact ⟨_, _, by simp, hsub.trans_eq hv.1, h1.trans_eq hv.2.2⟩
            | exact ⟨_, _, by simp, hsub.trans_eq hv.2.1, h1.trans_eq hv.2.2⟩
      rw [hA]
      exact notMem_fan_union h.nodup hdis (.inr hQ)
        (card_sideVerts (s := (new k, i)) (hP'.injective _)) hsub₁ hsub₂
    · obtain ⟨m, rfl⟩ := (hmem N).1 hN
      rw [hT, hnew, himg, image_subset_image_iff hp] at hNs
      have key : ∀ k l m : Fin 3, k ≠ l → (univ.erase (missedNew k)).erase (missedNew l) ⊆
          univ.erase (missedNew m) → m = k ∨ m = l := by decide +kernel
      exact (key k l m hkl hNs).imp (congrArg new) (congrArg new)

/-- The old tetrahedra of the pentagon are in different orbits. -/
theorem old_injective : Injective fun j => (![L₁, L₂] j).2 := by
  have hmem : ∀ j, ![L₁, L₂] j ∈ pre ++ L₁ :: L₂ :: post := Fin.forall_fin_two.2
    ⟨List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have hne : L₁ ≠ L₂ := fun e =>
    (List.nodup_cons.1 h.nodup_list.1.of_append_right).1 (e ▸ List.mem_cons_self)
  intro j j' e
  have := (h.eq_of_mul_eq (γ := 1) (δ := (![L₁, L₂] j).1 * (![L₁, L₂] j').1⁻¹) (hmem j) (hmem j')
    (Prod.ext (by rw [one_mul, inv_mul_cancel_right]) e)).2
  exact ((Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h' => absurd h' hne⟩,
    Fin.forall_fin_two.2 ⟨fun h' => absurd h' hne.symm, fun _ => rfl⟩⟩ :
      ∀ j j' : Fin 2, ![L₁, L₂] j = ![L₁, L₂] j' → j = j') j j' this)

/-- The new tetrahedra of a named pentagon are in different orbits. -/
theorem new_injective {p : Fin 5 → P} (hp : Injective p) {new : Fin 3 → G × T'.Tet}
    (hmem : ∀ k, new k ∈ [M₁, M₂, M₃])
    (hnew : ∀ k, tetVerts D'.liftVert (new k) = univ.image (p ∘ (missedNew k).succAbove)) :
    Injective fun k => (new k).2 := by
  intro k k' e
  have hm : ∀ k, new k ∈ pre' ++ M₁ :: M₂ :: M₃ :: post' := fun k => by
    have := hmem k
    simp at this ⊢
    tauto
  have := congrArg (tetVerts D'.liftVert) (h.eq_of_mul_eq' (γ := 1)
    (δ := (new k).1 * (new k').1⁻¹) (hm k) (hm k')
      (Prod.ext (by rw [one_mul, inv_mul_cancel_right]) e)).2
  rw [hnew, hnew, ← image_image, ← image_image, Fin.image_succAbove_univ,
    Fin.image_succAbove_univ, compl_singleton, compl_singleton] at this
  exact (show Injective missedNew by decide) (Finset.erase_injOn univ (mem_univ _) (mem_univ _)
    (Finset.image_injective hp this))

variable {A : Type*} [AddCommGroup A] [IsAddTorsionFree A] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {ξ : Shift G P A}
  (hM : Nonempty (Manifold3.BoundaryTori M r))
  (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
  (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hor : T.IsOrientedIdeal)
  (hor' : T'.IsOrientedIdeal) (hE : T.IsOneEfficient) (hE' : T'.IsOneEfficient)
  (hD : D.IsFaithful ξ) (hD' : D'.IsFaithful ξ) (f : P → OnePoint ℂ)
  (hpos : ∀ Q, ∀ L ∈ solid Q, IsPositiveTetrahedron (f ∘ D.liftVert L))
  (hpos' : ∀ Q, ∀ L ∈ solid' Q, IsPositiveTetrahedron (f ∘ D'.liftVert L))

include hM hfree hT hT' hor hor' hE hE' hD hD' hpos hpos'

/-- The link, when the five are named with the first positively. -/
theorem isIndexLinked_of_named {p : Fin 5 → P} (hp : Injective p) {new : Fin 3 → G × T'.Tet}
    (hmem : ∀ y, y ∈ [M₁, M₂, M₃] ↔ ∃ k, new k = y) {k₀ : Fin 3} (hk₀ : new k₀ = M₁)
    (hold : ∀ j, tetVerts D.liftVert (![L₁, L₂] j) = univ.image (p ∘ (missedOld j).succAbove))
    (hnew : ∀ k, tetVerts D'.liftVert (new k) = univ.image (p ∘ (missedNew k).succAbove))
    (O₀ : Perm (Fin 4)) (hO₀ : ∀ i, D.liftVert L₁ i = p ((missedOld 0).succAbove (O₀ i)))
    (hs₀ : Perm.sign O₀ = 1) : IsIndexLinked ξ D D' := by
  have hinj := h.filled.pairing.injective
  have hinj' := h.filled'.pairing.injective
  obtain ⟨hg, hg'⟩ := h.fst_liftNb_eq hp hmem hold hnew
  have hR : ∀ Q, ∀ L ∈ solid Q, ∀ L' ∈ solid' Q,
      tetVerts D.liftVert L = tetVerts D'.liftVert L' → AgreeOnSides D D' L L' :=
    fun Q L hL L' hL' hv => agreeOnSides_of_isPositiveTetrahedron hinj hinj' f hv (hpos Q L hL)
      (hpos' Q L' hL')
  have hseed : (∀ i j, sideVerts D.liftVert (L₁, i) = sideVerts D'.liftVert (M₁, j) →
      AgreeOnSides D D' (D.liftNb (L₁, i)).1 (D'.liftNb (M₁, j)).1) →
      ∀ i j, D.liftVert L₁ i = p (missedNew k₀) → D'.liftVert (new k₀) j = p (missedOld 0) →
        SameSide D D' (L₁, i) (new k₀, j) := by
    intro hb i j hi hj
    rw [hk₀] at hj ⊢
    have he : sideVerts D.liftVert (L₁, i) = sideVerts D'.liftVert (M₁, j) := by
      rw [sideVerts_eq_erase (hinj _), sideVerts_eq_erase (hinj' _), hi, hj,
        show tetVerts D.liftVert L₁ = _ from hold 0, show tetVerts D'.liftVert M₁ = _ from
          hk₀ ▸ hnew k₀, ← image_image, ← image_image, Fin.image_succAbove_univ,
        Fin.image_succAbove_univ, ← image_erase hp, ← image_erase hp, compl_singleton,
        compl_singleton, erase_right_comm]
    have := ((hb i j he) _ _ (by
      rw [h.filled.pairing.verts_nb, h.filled'.pairing.verts_nb]
      exact he)).nb hor hor'
    rwa [h.filled.pairing.nb_nb, h.filled'.pairing.nb_nb] at this
  have hpass : ∀ s s', AgreeOnSides D D' s.1 s'.1 →
      sideVerts D.liftVert s = sideVerts D'.liftVert s' →
      tetVerts D.liftVert (D.liftNb s).1 = tetVerts D'.liftVert (D'.liftNb s').1 →
        AgreeOnSides D D' (D.liftNb s).1 (D'.liftNb s').1 := fun _ _ hag he hv =>
    hag.nb hinj' hor hor' he hv
  have horb := h.exists_matched 1 (AgreeOnSides D D') hR (.inr hpass) fun hb x hx y hy => by
    simp only [one_mul] at hb ⊢
    obtain ⟨-, -, hag⟩ := exists_orders hinj hinj' hp (old := ![L₁, L₂]) hold hnew hor hor' hg hg'
      O₀ hO₀ hs₀ k₀ (hseed hb)
    obtain ⟨k, rfl⟩ := (hmem y).1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain rfl | rfl := hx
    exacts [hag 0 k, hag 1 k]
  have hag : ∀ L L', h.Keep L L' → AgreeOnSides D D' L L' := by
    rintro L L' (⟨Q, hQ, hQ', hv⟩ | ⟨i, hi, hz⟩ | ⟨γ, x, hx, rfl, rfl⟩)
    · exact hR Q L hQ L' hQ' hv
    · exact h.forall_zip_off _ hR hpass hi (L, L') hz
    · have := (horb.2.2.1 x hx).mul γ
      simpa only [one_mul] using this
  obtain ⟨ho, hn, -⟩ := exists_orders hinj hinj' hp (old := ![L₁, L₂]) hold hnew hor hor' hg hg'
    O₀ hO₀ hs₀ k₀ (hseed fun i j he =>
      horb.2.2.2 L₁ M₁ (.inr ⟨L₁, by simp, M₁, by simp, by simp, by simp⟩) i j he)
  have hrel : ∀ L L', Related ![L₁, L₂] new h.Keep L L' ↔ h.Rel L L' := fun L L' => by
    refine or_congr_right ⟨fun ⟨γ, j, k, e₁, e₂⟩ => ⟨γ, _, ?_, _, (hmem _).2 ⟨k, rfl⟩, e₁, e₂⟩,
      fun ⟨γ, x, hx, y, hy, e₁, e₂⟩ => ?_⟩
    · fin_cases j <;> simp
    · obtain ⟨k, rfl⟩ := (hmem y).1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain rfl | rfl := hx
      exacts [⟨γ, 0, k, e₁, e₂⟩, ⟨γ, 1, k, e₁, e₂⟩]
  have hlift : IsLiftedTwoThree D D' p ![L₁, L₂] new h.Keep :=
    { injective_p := hp
      injective := fun t i j e => hinj (1, t) (by simpa [liftVert] using e)
      injective' := fun t i j e => hinj' (1, t) (by simpa [liftVert] using e)
      old_injective := h.old_injective
      new_injective := h.new_injective hp (fun k => (hmem _).2 ⟨k, rfl⟩) hnew
      order_old := ho
      order_new := hn
      glued_old := hg
      glued_new := hg'
      notMem := fun L L' hk => ⟨fun j e => ?_, fun k e => ?_⟩
      exists_keep := fun L hL => h.exists_keep L fun γ x hx e => ?_
      exists_keep' := fun L' hL => h.exists_keep' L' fun γ y hy e => ?_
      keep_right_unique := h.keep_right_unique
      keep_left_unique := h.keep_left_unique
      keep_mul := h.keep_mul
      tetVerts_keep := fun L L' hk => (h.tetVerts_eq hk).symm
      even := fun L L' hk σ hσ => (hag L L' hk).sign_eq_one hinj' hσ
      related_nb := fun s s' hr he => (hrel _ _).2 (h.related_nb s s' ((hrel _ _).1 hr) he) }
  · exact hlift.isIndexLinked hM hfree hT hT' hE hE' hD hD'
  · exact (h.keep_ne hk (L.1 * (![L₁, L₂] j).1⁻¹)).1 _ (by fin_cases j <;> simp)
      (Prod.ext (by simp) e.symm)
  · exact (h.keep_ne hk (L'.1 * (new k).1⁻¹)).2 _ ((hmem _).2 ⟨k, rfl⟩)
      (Prod.ext (by simp) e.symm)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain rfl | rfl := hx
    exacts [hL 0 (congrArg Prod.snd e).symm, hL 1 (congrArg Prod.snd e).symm]
  · obtain ⟨k, rfl⟩ := (hmem y).1 hy
    exact hL k (congrArg Prod.snd e).symm

/-- **A pentagon links.** -/
theorem isIndexLinked : IsIndexLinked ξ D D' := by
  have hf := injective_fivePoints h.nodup
  have hv := h.verts
  have hv' := h.verts'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv hv'
  have hu : ∀ (i : Fin 5 → Fin 5) (m : Fin 5), univ.image ((![a, b, c, d, e] ∘ i) ∘ m.succAbove) =
      (univ.image (i ∘ m.succAbove)).image ![a, b, c, d, e] := fun i m => by
    rw [image_image]
    rfl
  have hset : ∀ i j k l : Fin 5, ({i, j, k, l} : Finset (Fin 5)).image ![a, b, c, d, e] =
      {![a, b, c, d, e] i, ![a, b, c, d, e] j, ![a, b, c, d, e] k, ![a, b, c, d, e] l} :=
    fun i j k l => by simp [image_insert]
  have hq : ∀ {i : Fin 5 → Fin 5} {m : Fin 5} {x y z w : Fin 5},
      univ.image (i ∘ m.succAbove) = {x, y, z, w} →
        univ.image ((![a, b, c, d, e] ∘ i) ∘ m.succAbove) =
          {![a, b, c, d, e] x, ![a, b, c, d, e] y, ![a, b, c, d, e] z, ![a, b, c, d, e] w} :=
    fun hi => by rw [hu, hi, hset]
  have hold : ∀ i : Fin 5 → Fin 5, univ.image (i ∘ (missedOld 0).succAbove) = {0, 1, 2, 3} →
      univ.image (i ∘ (missedOld 1).succAbove) = {0, 1, 3, 4} → ∀ j,
        tetVerts D.liftVert (![L₁, L₂] j) =
          univ.image ((![a, b, c, d, e] ∘ i) ∘ (missedOld j).succAbove) := fun i h0 h1 =>
    Fin.forall_fin_two.2 ⟨(hq h0).symm ▸ hv.1, (hq h1).symm ▸ hv.2⟩
  have hinj := h.filled.pairing.injective
  have hnew : ∀ i : Fin 5 → Fin 5, ∀ m : Fin 5,
      (univ.image (i ∘ m.succAbove) = {0, 2, 3, 4} →
        tetVerts D'.liftVert M₁ = univ.image ((![a, b, c, d, e] ∘ i) ∘ m.succAbove)) ∧
      (univ.image (i ∘ m.succAbove) = {0, 1, 2, 4} →
        tetVerts D'.liftVert M₂ = univ.image ((![a, b, c, d, e] ∘ i) ∘ m.succAbove)) ∧
      (univ.image (i ∘ m.succAbove) = {1, 2, 3, 4} →
        tetVerts D'.liftVert M₃ = univ.image ((![a, b, c, d, e] ∘ i) ∘ m.succAbove)) := fun i m =>
    ⟨fun e => (hq e).symm ▸ hv'.1, fun e => (hq e).symm ▸ hv'.2.1, fun e => (hq e).symm ▸ hv'.2.2⟩
  have hmem : ∀ {x y z : G × T'.Tet}, List.Perm [M₁, M₂, M₃] [x, y, z] →
      ∀ w, w ∈ [M₁, M₂, M₃] ↔ ∃ k, ![x, y, z] k = w := fun hxyz w => by
    rw [hxyz.mem_iff]
    simp [Fin.exists_fin_succ, eq_comm]
  set p₀ : Fin 5 → P := ![a, b, c, d, e] ∘ ![2, 0, 1, 3, 4] with hp₀
  have hold₀ := hold ![2, 0, 1, 3, 4] (by decide) (by decide)
  obtain ⟨O, hO⟩ := exists_order (hinj L₁) (m := missedOld 0) (p := p₀) (hold₀ 0)
  obtain hs | hs := Int.units_eq_one_or (Perm.sign O)
  · exact h.isIndexLinked_of_named hM hfree hT hT' hor hor' hE hE' hD hD' f hpos hpos'
      (hf.comp (by decide : Injective ![(2 : Fin 5), 0, 1, 3, 4])) (new := ![M₃, M₁, M₂])
      (hmem (List.perm_append_comm (l₁ := [M₁, M₂]) (l₂ := [M₃]))) (k₀ := 1) rfl hold₀
      (Fin.forall_fin_succ.2 ⟨(hnew _ _).2.2 (by decide),
        Fin.forall_fin_two.2 ⟨(hnew _ _).1 (by decide), (hnew _ _).2.1 (by decide)⟩⟩) O hO hs
  · refine h.isIndexLinked_of_named hM hfree hT hT' hor hor' hE hE' hD hD' f hpos hpos'
      (hf.comp (by decide : Injective ![(2 : Fin 5), 1, 0, 3, 4])) (new := ![M₁, M₃, M₂])
      (hmem ((List.Perm.swap M₃ M₂ []).cons M₁)) (k₀ := 0) rfl
      (hold _ (by decide) (by decide))
      (Fin.forall_fin_succ.2 ⟨(hnew _ _).1 (by decide),
        Fin.forall_fin_two.2 ⟨(hnew _ _).2.2 (by decide), (hnew _ _).2.1 (by decide)⟩⟩)
      (swap 1 2 * O) (fun i => ?_) (by rw [Perm.sign_mul, hs, Perm.sign_swap (by decide)]; rfl)
    have key : ∀ x : Fin 4, ![2, 0, 1, 3, 4] ((missedOld 0).succAbove x) =
        (![2, 1, 0, 3, 4] ((missedOld 0).succAbove (swap (1 : Fin 4) 2 x)) : Fin 5) := by decide
    rw [hO i, hp₀]
    exact congrArg ![a, b, c, d, e] (key (O i))

end IsPentagonFilling

end Development

end SpineCalculus

end
