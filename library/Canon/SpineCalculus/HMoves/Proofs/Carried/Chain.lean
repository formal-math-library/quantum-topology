/-
Chains of starrings between weights and their subdivisions.
-/
import Canon.Bridge.Proofs.Stellar.PLHomeomorph
import Canon.SpineCalculus.HMoves.Proofs.Carried.Welding
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue

/-!
# Chains of starrings

Linear subdivisions of weights are reached from the weights by starring edges, by welding, by
renaming vertices and by isotopies which keep the closed simplices of the base, through weights
which are all exact over the base. So an equivalence closed under these steps relates weights to
their linear subdivisions.

## Main definitions

* `SpineCalculus.IsStepClosed`: an equivalence of weights closed under the steps.

## Main results

* `SpineCalculus.IsStepClosed.rel_of_linked`: weights with linked complexes are related.
-/

noncomputable section

open Set Manifold3
open scoped unitInterval
open Canon.Stellar (IsComplex EdgeStep Linked Label baseLabel baseFaces labelledFaces starEdge verts
  carrier)

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {V : Type} [DecidableEq V]

/-- An equivalence of weights exact over a base which relates weights differing by an isotopy
that keeps the closed simplices of the base, renamed weights, and weights before and after an edge
is starred at a vertex carried by the union of the carriers of its ends. -/
structure IsStepClosed (B : Weights M V)
    (R : (Σ U : Type, Weights M U) → (Σ U : Type, Weights M U) → Prop) : Prop where
  equivalence : Equivalence R
  isotopy : ∀ {U : Type} {W W' : Weights M U} {car : U → Finset V}, W.faces.Finite →
    IsExactOver W B car → IsExactOver W' B car → W.faces = W'.faces →
    ∀ H : I → M ≃ₜ M, Continuous (fun q : I × M => H q.1 q.2) → H 0 = Homeomorph.refl M →
    (∀ x p, W'.weight x (H 1 p) = W.weight x p) →
    (∀ t s, s ∈ B.faces → H t '' B.closedFace s = B.closedFace s) → R ⟨U, W⟩ ⟨U, W'⟩
  relabel : ∀ {U U' : Type} [DecidableEq U'] {W : Weights M U} {car : U → Finset V},
    W.faces.Finite → IsExactOver W B car →
    ∀ (f : U → U') (g : U' → U) (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v),
      R ⟨U, W⟩ ⟨U', W.relabel f g hgf⟩
  stellar : ∀ {U : Type} [DecidableEq U] {W : Weights M U} {car : U → Finset V},
    W.faces.Finite → IsExactOver W B car →
    ∀ {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (he : {a, w} ∈ W.faces)
      (hc : {c} ∉ W.faces), car c = car a ∪ car w →
      R ⟨U, W⟩ ⟨U, W.stellar haw hca hcw he hc⟩

variable {B : Weights M V} {R : (Σ U : Type, Weights M U) → (Σ U : Type, Weights M U) → Prop}
  {U : Type}

/-- Exact weights with the same simplices are related. -/
theorem IsStepClosed.rel_of_faces_eq [T2Space M] (hR : IsStepClosed B R) (hB : B.faces.Finite)
    {W W' : Weights M U} {car : U → Finset V} (hfin : W.faces.Finite) (hW : IsExactOver W B car)
    (hW' : IsExactOver W' B car) (hf : W.faces = W'.faces) : R ⟨U, W⟩ ⟨U, W'⟩ := by
  obtain ⟨H, hc, h0, h1, hH⟩ := exists_isotopy_of_isExactOver hB hW hW' hf
  exact hR.isotopy hfin hW hW' hf H hc h0 h1 hH

variable [DecidableEq U]

/-- A starred edge carries exact weights both ways, and relates them. -/
theorem IsStepClosed.rel_of_starEdge [T2Space M] (hR : IsStepClosed B R) (hB : B.faces.Finite)
    {car : U → Finset V} {A : Set (Finset U)} (hA : IsComplex A) {u v w : U} (huv : u ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (hw : w ∉ verts A) (hcw : car w = car u ∪ car v) :
    ((∃ W : Weights M U, W.faces = {s ∈ A | s.Nonempty} ∧ IsExactOver W B car) ↔
      ∃ W : Weights M U, W.faces = {s ∈ starEdge u v w A | s.Nonempty} ∧ IsExactOver W B car) ∧
    ∀ W W' : Weights M U, W.faces = {s ∈ A | s.Nonempty} → IsExactOver W B car →
      W'.faces = {s ∈ starEdge u v w A | s.Nonempty} → IsExactOver W' B car →
      R ⟨U, W⟩ ⟨U, W'⟩ := by
  have hfin : ∀ {W : Weights M U}, W.faces = {s ∈ A | s.Nonempty} → W.faces.Finite := fun h =>
    h ▸ hA.finite.subset fun s hs => hs.1
  by_cases he : {u, v} ∈ A
  · have hedge : ∀ {W : Weights M U}, W.faces = {s ∈ A | s.Nonempty} →
        {u, v} ∈ W.faces ∧ {w} ∉ W.faces := fun h => by
      rw [h]
      exact ⟨⟨he, Finset.insert_nonempty u {v}⟩,
        fun h' => hw ((singleton_mem_iff_mem_verts hA).1 h'.1)⟩
    refine ⟨⟨fun ⟨W, hWf, hW⟩ => ⟨_, mem_stellar_faces_iff hA hWf huv hwu hwv (hedge hWf).1
      (hedge hWf).2, (isExactOver_stellar_iff huv hwu hwv _ _ hcw).2 hW⟩,
      fun ⟨W', hWf', hW'⟩ => ?_⟩, fun W W' hWf hW hWf' hW' => ?_⟩
    · obtain ⟨W, he', hc', hWf, hwt⟩ := exists_weld hA huv hwu hwv hw he hWf'
        (hWf' ▸ hA.starEdge.finite.subset fun s hs => hs.1)
      refine ⟨W, hWf, (isExactOver_stellar_iff huv hwu hwv he' hc' hcw).1 fun p x => ?_⟩
      rw [carrier_eq_of_weight (W' := W') fun y => hwt y p]
      exact hW' p x
    · have hs := (isExactOver_stellar_iff huv hwu hwv (hedge hWf).1 (hedge hWf).2 hcw).2 hW
      have hsf := mem_stellar_faces_iff hA hWf huv hwu hwv (hedge hWf).1 (hedge hWf).2
      exact hR.equivalence.trans (hR.stellar (hfin hWf) hW huv hwu hwv _ _ hcw)
        (hR.rel_of_faces_eq hB (hsf ▸ hA.starEdge.finite.subset fun s hs => hs.1) hs hW'
          (hsf.trans hWf'.symm))
  · rw [Canon.Stellar.starEdge_eq_self (fun s hs h => he (hA.mono hs h)) hw]
    exact ⟨Iff.rfl, fun W W' hWf hW hWf' hW' =>
      hR.rel_of_faces_eq hB (hfin hWf) hW hW' (hWf.trans hWf'.symm)⟩

/-- Renamed vertices carry exact weights both ways, and relate them. -/
theorem IsStepClosed.rel_of_rename [T2Space M] (hR : IsStepClosed B R) (hB : B.faces.Finite)
    {car : U → Finset V} {A : Set (Finset U)} (hA : IsComplex A) {e : U → U}
    (he : InjOn e (verts A)) (hcar : ∀ x ∈ verts A, car (e x) = car x) :
    ((∃ W : Weights M U, W.faces = {s ∈ A | s.Nonempty} ∧ IsExactOver W B car) ↔
      ∃ W : Weights M U, W.faces = {s ∈ Finset.image e '' A | s.Nonempty} ∧
        IsExactOver W B car) ∧
    ∀ W W' : Weights M U, W.faces = {s ∈ A | s.Nonempty} → IsExactOver W B car →
      W'.faces = {s ∈ Finset.image e '' A | s.Nonempty} → IsExactOver W' B car →
      R ⟨U, W⟩ ⟨U, W'⟩ := by
  classical
  let g : U → U := fun y => if h : ∃ x ∈ verts A, e x = y then h.choose else y
  have hg : ∀ x ∈ verts A, g (e x) = x := fun x hx => by
    have h : ∃ x' ∈ verts A, e x' = e x := ⟨x, hx, rfl⟩
    simp only [g, dif_pos h]
    exact he h.choose_spec.1 hx h.choose_spec.2
  have hge : ∀ {s}, s ∈ A → (s.image e).image g = s := fun {s} hs => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun x hx => hg x ⟨s, hs, hx⟩).trans Finset.image_id
  have hgf : ∀ {W : Weights M U}, W.faces = {s ∈ A | s.Nonempty} →
      ∀ s ∈ W.faces, ∀ v ∈ s, g (e v) = v := fun h s hs v hv => hg v ⟨s, (h ▸ hs).1, hv⟩
  have hfe : ∀ {W : Weights M U}, W.faces = {s ∈ Finset.image e '' A | s.Nonempty} →
      ∀ s ∈ W.faces, ∀ v ∈ s, e (g v) = v := fun h s hs v hv => by
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := h ▸ hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [hg x ⟨r, hr, hx⟩]
  have himg : ∀ (W : Weights M U) (h : W.faces = {s ∈ A | s.Nonempty}),
      (W.relabel e g (hgf h)).faces = {s ∈ Finset.image e '' A | s.Nonempty} := fun W h => by
    show Finset.image e '' W.faces = _
    rw [h]
    ext s
    constructor
    · rintro ⟨r, ⟨hr, hne⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hr, hne.image e⟩
    · rintro ⟨⟨r, hr, rfl⟩, hne⟩
      exact ⟨r, ⟨hr, Finset.image_nonempty.1 hne⟩, rfl⟩
  have hexact : ∀ (W : Weights M U) (h : W.faces = {s ∈ A | s.Nonempty}),
      IsExactOver W B car → IsExactOver (W.relabel e g (hgf h)) B car := fun W h hW =>
    hW.relabel e g _ fun x hx => hcar x ((singleton_mem_iff_mem_verts hA).1 (h ▸ hx).1)
  refine ⟨⟨fun ⟨W, hWf, hW⟩ => ⟨_, himg W hWf, hexact W hWf hW⟩, fun ⟨W', hWf', hW'⟩ => ?_⟩,
    fun W W' hWf hW hWf' hW' => ?_⟩
  · refine ⟨W'.relabel g e (hfe hWf'), ?_, hW'.relabel g e _ fun x hx => ?_⟩
    · show Finset.image g '' W'.faces = _
      rw [hWf']
      ext s
      constructor
      · rintro ⟨_, ⟨⟨r, hr, rfl⟩, hne⟩, rfl⟩
        rw [hge hr]
        exact ⟨hr, Finset.image_nonempty.1 hne⟩
      · rintro ⟨hs, hne⟩
        exact ⟨s.image e, ⟨mem_image_of_mem _ hs, hne.image e⟩, hge hs⟩
    · obtain ⟨⟨r, hr, hrx⟩, -⟩ := hWf' ▸ hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hrx.symm ▸ Finset.mem_singleton_self x :
        x ∈ Finset.image e r)
      rw [hg y ⟨r, hr, hy⟩, hcar y ⟨r, hr, hy⟩]
  · have hfin : W.faces.Finite := hWf ▸ hA.finite.subset fun s hs => hs.1
    exact hR.equivalence.trans (hR.relabel hfin hW e g (hgf hWf))
      (hR.rel_of_faces_eq hB (hfin.image _) (hexact W hWf hW) hW' ((himg W hWf).trans hWf'.symm))

/-- **Linked complexes carry related weights.** Along a link exact weights exist on either
complex, and those of one are related to those of the other. -/
theorem IsStepClosed.rel_of_linked [T2Space M] (hR : IsStepClosed B R) (hB : B.faces.Finite)
    {car : U → Finset V} {K : Set (Finset V)} {A A' : Set (Finset U)}
    (h : Linked car K A A') (hA : A.Finite) :
    A'.Finite ∧
    ((∃ W : Weights M U, W.faces = {s ∈ A | s.Nonempty} ∧ IsExactOver W B car) ↔
      ∃ W : Weights M U, W.faces = {s ∈ A' | s.Nonempty} ∧ IsExactOver W B car) ∧
    ∀ W W' : Weights M U, W.faces = {s ∈ A | s.Nonempty} → IsExactOver W B car →
      W'.faces = {s ∈ A' | s.Nonempty} → IsExactOver W' B car → R ⟨U, W⟩ ⟨U, W'⟩ := by
  suffices key : (A.Finite ↔ A'.Finite) ∧ (A.Finite →
      ((∃ W : Weights M U, W.faces = {s ∈ A | s.Nonempty} ∧ IsExactOver W B car) ↔
        ∃ W : Weights M U, W.faces = {s ∈ A' | s.Nonempty} ∧ IsExactOver W B car) ∧
      ∀ W W' : Weights M U, W.faces = {s ∈ A | s.Nonempty} → IsExactOver W B car →
        W'.faces = {s ∈ A' | s.Nonempty} → IsExactOver W' B car → R ⟨U, W⟩ ⟨U, W'⟩) from
    ⟨key.1.1 hA, key.2 hA⟩
  clear hA
  induction h with
  | rel A A' h =>
    cases h with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      exact ⟨iff_of_true hA.finite hA.starEdge.finite,
        fun _ => hR.rel_of_starEdge hB hA huv hwu hwv hw hcw⟩
    | rename e hA he hcar hc hc' =>
      exact ⟨iff_of_true hA.finite (hA.finite.image _), fun _ => hR.rel_of_rename hB hA he hcar⟩
  | refl A =>
    exact ⟨Iff.rfl, fun hA => ⟨Iff.rfl, fun W W' hWf hW hWf' hW' =>
      hR.rel_of_faces_eq hB (hWf ▸ hA.subset fun s hs => hs.1) hW hW' (hWf.trans hWf'.symm)⟩⟩
  | symm A A' _ ih =>
    exact ⟨ih.1.symm, fun hA => ⟨(ih.2 (ih.1.2 hA)).1.symm, fun W W' hWf hW hWf' hW' =>
      hR.equivalence.symm ((ih.2 (ih.1.2 hA)).2 W' W hWf' hW' hWf hW)⟩⟩
  | trans A A' A'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hA => ⟨(ih.2 hA).1.trans (ih'.2 (ih.1.1 hA)).1,
      fun W W' hWf hW hWf' hW' => ?_⟩⟩
    obtain ⟨W₁, hWf₁, hW₁⟩ := (ih.2 hA).1.1 ⟨W, hWf, hW⟩
    exact hR.equivalence.trans ((ih.2 hA).2 W W₁ hWf hW hWf₁ hW₁)
      ((ih'.2 (ih.1.1 hA)).2 W₁ W' hWf₁ hW₁ hWf' hW')

end SpineCalculus

end
