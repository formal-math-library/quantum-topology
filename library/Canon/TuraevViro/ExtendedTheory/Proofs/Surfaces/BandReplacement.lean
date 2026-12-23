/-
One more band in two surfaces that differ by a replacement of their parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosureSquare
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.KeptPart
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandSteps

/-!
# Bands and replacements

Two banded surfaces differ by a replacement of their parts when their rims have the same places
in the union and simplices at one place lie in both parts or in neither.  A replacement of the
surfaces with some bands then restricts to the surfaces with one band less, and the maps of the
band intertwine the maps of the two replacements.

## Main definitions

* `TuraevViro.Surfaces.IsBandedReplacement`: the agreement.

## Main results

* `TuraevViro.Surfaces.IsBandedReplacement.exists_replacement`: one band less.
* `TuraevViro.Surfaces.IsBandedReplacement.exists_square`: **the band intertwines the maps.**
-/

universe w v u

open PreAbstractSimplicialComplex StringNet Function TuraevViro.Excision
open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace TuraevViro.Surfaces

variable {n n' nS nS' mW mM N : ℕ} {J ι ι' : Type}

/-- Two banded surfaces have their rims at the same places, contain the replaced parts in their
parts, and agree on which common simplices are in the parts and on their orientations. -/
structure IsBandedReplacement (KS : PreAbstractSimplicialComplex (Fin nS))
    (KS' : PreAbstractSimplicialComplex (Fin nS')) (e : Fin nS → Fin n) (e' : Fin nS' → Fin n')
    (q : Fin n → Fin mM) (q' : Fin n' → Fin mM) (K : PreAbstractSimplicialComplex (Fin n))
    (P : Set (Fin 3 → Fin n)) (K₀ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n)
    (K' : PreAbstractSimplicialComplex (Fin n')) (P' : Set (Fin 3 → Fin n'))
    (K₀' : PreAbstractSimplicialComplex (Fin n')) (gA' gR' : Fin N → Fin n') : Prop where
  image_left : ∀ s ∈ KS.faces, s.image e ∈ K₀.faces
  image_right : ∀ s ∈ KS'.faces, s.image e' ∈ K₀'.faces
  rim_A : ∀ u, q (gA u) = q' (gA' u)
  rim_R : ∀ u, q (gR u) = q' (gR' u)
  part_iff : ∀ s ∈ K.faces, ∀ s' ∈ K'.faces, s.image q = s'.image q' →
    (s ∈ K₀.faces ↔ s' ∈ K₀'.faces)
  orientation : ∀ a b c a' b' c', q a = q' a' → q b = q' b' → q c = q' c' → {a, b, c} ∈ K.faces →
    {a', b', c'} ∈ K'.faces → (![a, b, c] ∈ P ↔ ![a', b', c'] ∈ P')

/-- The vertices of a triangle are the starts of its sides. -/
theorem image_eq_walk {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (T : DiscClosure K P v) (t : K.OrdTriangle) (f : Fin n → Fin mM) :
    ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).image f =
      ((walk T.toMap (T.base.1 (Sum.inl t))).map fun d => f d.1.1).toFinset := by
  classical
  rw [T.walk_triangle t]
  generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) = b
  ext y
  cases b <;> simp [OrdTriangle.side, Dart.swap]
  tauto

/-- Subsets with one image in a union are the images of one set of kept vertices. -/
theorem exists_kept_image {nR : ℕ} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
    {iR : Fin nR → Fin n} {iR' : Fin nR → Fin n'}
    (hcover : ∀ x x', q x = q' x' → ∃ y, iR y = x ∧ iR' y = x') {s : Finset (Fin n)}
    {s' : Finset (Fin n')} (h : s.image q = s'.image q') :
    ∃ u : Finset (Fin nR), u.image iR = s ∧ u.image iR' = s' := by
  classical
  refine ⟨Finset.univ.filter fun y => iR y ∈ s ∧ iR' y ∈ s', Finset.ext fun x => ?_,
    Finset.ext fun x' => ?_⟩
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hy).2.1
    · obtain ⟨x', hx', e⟩ := Finset.mem_image.1 (h.subset (Finset.mem_image_of_mem q hx))
      obtain ⟨y, rfl, rfl⟩ := hcover x x' e.symm
      exact Finset.mem_image_of_mem iR (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hx'⟩)
  · refine ⟨fun hx => ?_, fun hx' => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hy).2.2
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (h.symm.subset (Finset.mem_image_of_mem q' hx'))
      obtain ⟨y, rfl, rfl⟩ := hcover x x' e
      exact Finset.mem_image_of_mem iR' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hx'⟩)

namespace IsBandedReplacement

variable {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ι → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ι → Fin nS'}
  {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex SS SS' LW QW}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {M : PreAbstractSimplicialComplex (Fin mM)}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)}
  {gA gR : Fin N → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {K₀' : PreAbstractSimplicialComplex (Fin n')}
  {P₀' : Set (Fin 3 → Fin n')} {gA' gR' : Fin N → Fin n'} {col : Fin N → J}
  {nxt : Equiv.Perm (Fin N)}
  (hb : IsBandedReplacement KS KS' e e' q q' K P K₀ gA gR K' P' K₀' gA' gR')
include hb

/-- The agreement, backwards. -/
theorem symm : IsBandedReplacement KS' KS e' e q' q K' P' K₀' gA' gR' K P K₀ gA gR where
  image_left := hb.image_right
  image_right := hb.image_left
  rim_A u := (hb.rim_A u).symm
  rim_R u := (hb.rim_R u).symm
  part_iff s hs s' hs' he := (hb.part_iff s' hs' s hs he.symm).symm
  orientation a b c a' b' c' ha hb' hc hf hf' :=
    (hb.orientation a' b' c' a b c ha.symm hb'.symm hc.symm hf' hf).symm

/-- The rims have the same places, numbered as one family. -/
theorem rim_eq (z : Fin (N + N)) :
    q ((Fin.addCases gR gA : Fin (N + N) → Fin n) z) =
      q' ((Fin.addCases gR' gA' : Fin (N + N) → Fin n') z) := by
  induction z using Fin.addCases with
  | left u => simp only [Fin.addCases_left]; exact hb.rim_R u
  | right u => simp only [Fin.addCases_right]; exact hb.rim_A u

/-- A common simplex on the rims of a circle is on them on the other side. -/
theorem isOnRim (hq' : Function.Injective q') {j : J} {s : Finset (Fin n)} {s' : Finset (Fin n')}
    (hss : s.image q = s'.image q') (hs : ∀ x ∈ s, IsOnRim gA gR col j x) :
    ∀ x ∈ s', IsOnRim gA' gR' col j x := fun x hx => by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hss.symm.subset (Finset.mem_image_of_mem q' hx))
  obtain ⟨u, hu, hu'⟩ := hs y hy
  refine ⟨u, hu, hu'.imp (fun e₁ => hq' ?_) fun e₁ => hq' ?_⟩
  · rw [← hyx, e₁, hb.rim_A]
  · rw [← hyx, e₁, hb.rim_R]

/-- Common simplices are in both intermediate surfaces or in neither. -/
theorem mem_iff (hq : Function.Injective q) (hq' : Function.Injective q') {S : Set J}
    {s : Finset (Fin n)}
    {s' : Finset (Fin n')} (hs : s ∈ K.faces) (hs' : s' ∈ K'.faces)
    (hss : s.image q = s'.image q') :
    s ∈ (bandComplex K K₀ gA gR col S).faces ↔ s' ∈ (bandComplex K' K₀' gA' gR' col S).faces :=
  ⟨fun h => ⟨hs', h.2.imp (hb.part_iff s hs s' hs' hss).1
      fun ⟨j, hj, hr⟩ => ⟨j, hj, hb.isOnRim hq' hss hr⟩⟩,
    fun h => ⟨hs, h.2.imp (hb.part_iff s hs s' hs' hss).2
      fun ⟨j, hj, hr⟩ => ⟨j, hj, hb.symm.isOnRim hq hss.symm hr⟩⟩⟩

variable {v : ι' → Fin n} {v' : ι' → Fin n'} {mk : J → Fin N} {S : Set J} {j₀ : J}

/-- **One band less.**  A replacement of the surfaces with some bands restricts to those with
one band less. -/
theorem exists_replacement (h : IsBanded K P K₀ P₀ gA gR col nxt)
    (h' : IsBanded K' P' K₀' P₀' gA' gR' col nxt) (hmk : ∀ j, col (mk j) = j) (hj₀ : j₀ ∉ S)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    (U' : DiscClosure (bandComplex K' K₀' gA' gR' col S) (bandOrientation K' P' K₀' gA' gR' col S)
      (bandMarked v' gA' gR' mk S))
    {ι₁ : Type} {v₁ : ι₁ → Fin n} {v₁' : ι₁ → Fin n'}
    {T : DiscClosure (bandComplex K K₀ gA gR col (insert j₀ S))
      (bandOrientation K P K₀ gA gR col (insert j₀ S)) v₁}
    {T' : DiscClosure (bandComplex K' K₀' gA' gR' col (insert j₀ S))
      (bandOrientation K' P' K₀' gA' gR' col (insert j₀ S)) v₁'}
    (jD : ι₁ → ι' ⊕ {j : J // j ∉ S} × Bool)
    (hex : ∀ x, x ≠ Sum.inr (⟨j₀, hj₀⟩, true) → x ≠ Sum.inr (⟨j₀, hj₀⟩, false) →
      ∃ c, jD c = x)
    (hT : ∀ c, (walk T.toMap (T.base.1 (Sum.inr c))).map (·.1) =
      (walk U.toMap (U.base.1 (Sum.inr (jD c)))).map fun d => (id d.1.1, id d.1.2))
    (hT' : ∀ c, (walk T'.toMap (T'.base.1 (Sum.inr c))).map (·.1) =
      (walk U'.toMap (U'.base.1 (Sum.inr (jD c)))).map fun d => (id d.1.1, id d.1.2))
    (hrep : IsReplacement W T T' M e e' q q' g) :
    IsReplacement W U U' (imageUnion (bandComplex K K₀ gA gR col S) LW q g) e e' q q' g := by
  classical
  have hq := hrep.source_pushout.strictMono_inl
  have hq' := hrep.target_pushout.strictMono_inl
  have hle : ∀ {s}, s ∈ (bandComplex K K₀ gA gR col S).faces →
      s ∈ (bandComplex K K₀ gA gR col (insert j₀ S)).faces := fun {s} hs =>
    ⟨hs.1, hs.2.imp_right fun ⟨i, hi, hr⟩ => ⟨i, Set.mem_insert_of_mem _ hi, hr⟩⟩
  have hle' : ∀ {s}, s ∈ (bandComplex K' K₀' gA' gR' col S).faces →
      s ∈ (bandComplex K' K₀' gA' gR' col (insert j₀ S)).faces := fun {s} hs =>
    ⟨hs.1, hs.2.imp_right fun ⟨i, hi, hr⟩ => ⟨i, Set.mem_insert_of_mem _ hi, hr⟩⟩
  have hvert : ∀ x : Fin n, {x} ∈ (bandComplex K K₀ gA gR col S).faces := fun x => by
    obtain ⟨d, rfl⟩ := h.coherent₀.dart_at x
    have hd := (K₀.isRelLowerSet_faces d.2.2).2
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
    exact ⟨h.le _ hd, Or.inl hd⟩
  have hvert' : ∀ x : Fin n', {x} ∈ (bandComplex K' K₀' gA' gR' col S).faces := fun x => by
    obtain ⟨d, rfl⟩ := h'.coherent₀.dart_at x
    have hd := (K₀'.isRelLowerSet_faces d.2.2).2
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
    exact ⟨h'.le _ hd, Or.inl hd⟩
  have hM : ∀ x, {x} ∈ (imageUnion (bandComplex K K₀ gA gR col S) LW q g).faces := fun x => by
    rcases hrep.source_pushout.mem_range_vertex x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨_, hvert y, Finset.image_singleton q y⟩
    · exact Or.inr ⟨_, W.singleton_mem y, Finset.image_singleton g y⟩
  refine ⟨?_, ?_, fun x => ?_⟩
  · exact {
      strictMono_left := hrep.source_pushout.strictMono_left
      strictMono_right := hrep.source_pushout.strictMono_right
      strictMono_inl := hq
      strictMono_inr := hrep.source_pushout.strictMono_inr
      image_left_mem := fun s hs => ⟨h.le _ (hb.image_left s hs), Or.inl (hb.image_left s hs)⟩
      image_right_mem := hrep.source_pushout.image_right_mem
      comp_eq := hrep.source_pushout.comp_eq
      faces_iff := fun s => Iff.rfl
      common := fun t ht => hrep.source_pushout.common t (hle ht)
      singleton_mem_left := hvert
      singleton_mem_right := W.singleton_mem
      singleton_mem := hM }
  · exact {
      strictMono_left := hrep.target_pushout.strictMono_left
      strictMono_right := hrep.target_pushout.strictMono_right
      strictMono_inl := hq'
      strictMono_inr := hrep.source_pushout.strictMono_inr
      image_left_mem := fun s hs => ⟨h'.le _ (hb.image_right s hs), Or.inl (hb.image_right s hs)⟩
      image_right_mem := hrep.target_pushout.image_right_mem
      comp_eq := hrep.target_pushout.comp_eq
      faces_iff := fun s => by
        constructor
        · rintro (⟨t, ht, rfl⟩ | hw)
          · rcases (hrep.target_pushout.faces_iff _).1
              (hrep.source_pushout.image_inl_mem t (hle ht)) with ⟨t', ht', he⟩ | hw
            · exact Or.inl ⟨t', (hb.mem_iff hq.injective hq'.injective ht.1 ht'.1 he.symm).1 ht, he⟩
            · exact Or.inr hw
          · exact Or.inr hw
        · rintro (⟨t', ht', rfl⟩ | hw)
          · rcases (hrep.source_pushout.faces_iff _).1
              (hrep.target_pushout.image_inl_mem t' (hle' ht')) with ⟨t, ht, he⟩ | hw
            · exact Or.inl ⟨t, (hb.mem_iff hq.injective hq'.injective ht.1 ht'.1 he).2 ht', he⟩
            · exact Or.inr hw
          · exact Or.inr hw
      common := fun t ht => hrep.target_pushout.common t (hle' ht)
      singleton_mem_left := hvert'
      singleton_mem_right := W.singleton_mem
      singleton_mem := hM }
  · have hmap : ∀ {m : ℕ} {A : PreAbstractSimplicialComplex (Fin m)} (l : List A.Dart)
        (f : Fin m → Fin mM),
        l.map (fun d => (f d.1.1, f d.1.2)) = (l.map (·.1)).map (Prod.map f f) := fun l f => by
      rw [List.map_map]
      rfl
    by_cases hxt : x = Sum.inr (⟨j₀, hj₀⟩, true)
    · subst hxt
      rw [hmap, hmap, (h.walk_rims hmk hj₀ U).1, (h'.walk_rims hmk hj₀ U').1, List.map_map,
        List.map_map]
      exact List.map_congr_left fun l _ => Prod.ext (hb.rim_A _) (hb.rim_A _)
    by_cases hxf : x = Sum.inr (⟨j₀, hj₀⟩, false)
    · subst hxf
      rw [hmap, hmap, (h.walk_rims hmk hj₀ U).2, (h'.walk_rims hmk hj₀ U').2, List.map_map,
        List.map_map]
      exact List.map_congr_left fun l _ => Prod.ext (hb.rim_R _) (hb.rim_R _)
    obtain ⟨c, rfl⟩ := hex x hxt hxf
    have hd := hrep.disc_sides c
    rw [hmap, hmap, hT, hT'] at hd
    rw [hmap, hmap]
    exact hd

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The band intertwines the maps of the replacements.** -/
theorem exists_square (h : IsBanded K P K₀ P₀ gA gR col nxt)
    (h' : IsBanded K' P' K₀' P₀' gA' gR' col nxt) (hmk : ∀ j, col (mk j) = j) (hj₀ : j₀ ∉ S)
    {U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)}
    {U' : DiscClosure (bandComplex K' K₀' gA' gR' col S) (bandOrientation K' P' K₀' gA' gR' col S)
      (bandMarked v' gA' gR' mk S)}
    {S₁ : Set J} (hS₁ : S₁ = insert j₀ S) {ι₁ : Type} {v₁ : ι₁ → Fin n} {v₁' : ι₁ → Fin n'}
    {T : DiscClosure (bandComplex K K₀ gA gR col S₁) (bandOrientation K P K₀ gA gR col S₁) v₁}
    {T' : DiscClosure (bandComplex K' K₀' gA' gR' col S₁)
      (bandOrientation K' P' K₀' gA' gR' col S₁) v₁'}
    {jD : ι₁ → ι' ⊕ {j : J // j ∉ S} × Bool}
    {α I : Type} {word : I → List α} {L : List α} {Pl : MergePlan word L}
    {emb : α → (bandComplex K K₀ gA gR col S₁).Dart}
    {emb' : α → (bandComplex K' K₀' gA' gR' col S₁).Dart}
    {tri : I → (bandComplex K K₀ gA gR col S₁).OrdTriangle}
    {tri' : I → (bandComplex K' K₀' gA' gR' col S₁).OrdTriangle}
    {c : (bandComplex K K₀ gA gR col S₁).Dart} {c' : (bandComplex K' K₀' gA' gR' col S₁).Dart}
    (hemb : ∀ y, q (emb y).1.1 = q' (emb' y).1.1 ∧ q (emb y).1.2 = q' (emb' y).1.2)
    (hcut : q c.1.1 = q' c'.1.1 ∧ q c.1.2 = q' c'.1.2)
    (hc : IsBandClosure Pl U T (Sum.inr (⟨j₀, hj₀⟩, true)) (Sum.inr (⟨j₀, hj₀⟩, false)) id jD emb
      tri c)
    (hc' : IsBandClosure Pl U' T' (Sum.inr (⟨j₀, hj₀⟩, true)) (Sum.inr (⟨j₀, hj₀⟩, false)) id jD
      emb' tri' c')
    (hrep : IsReplacement W T T' M e e' q q' g) (hs : Pl.spokes ≠ [])
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∃ h₀ : IsReplacement W U U' (imageUnion (bandComplex K K₀ gA gR col S) LW q g) e e' q q' g,
      ∀ (Y : ι' ⊕ {j : J // j ∉ S} × Bool → Center C)
        (π : Y (Sum.inr (⟨j₀, hj₀⟩, false)) ⊗ Y (Sum.inr (⟨j₀, hj₀⟩, true)) ⟶ 𝟙_ (Center C)),
        hrep.partialMap k (Y ∘ jD) r D ∘ₗ hc.isBandGluing.bandMap k hs Y ⟨r.1, r.2.1⟩ π =
          hc'.isBandGluing.bandMap k hs Y ⟨r.1, r.2.1⟩ π ∘ₗ h₀.partialMap k Y r D := by
  classical
  subst hS₁
  have h₀ := hb.exists_replacement h h' hmk hj₀ U U' jD hc.exists_disc hc.disc_sides
    hc'.disc_sides hrep
  refine ⟨h₀, fun Y π => ?_⟩
  obtain ⟨nR, iR, iR', hiR, hiR', hcomp, hcover⟩ := exists_keptVertices
    hrep.source_pushout.strictMono_inl hrep.target_pushout.strictMono_inl
  have hk₀ := h₀.isKeptPart hiR hiR' hcomp hcover fun a b c a' b' c' ha hb' hc₁ hf hf' =>
    ⟨fun hp => ⟨(hb.orientation a b c a' b' c' ha hb' hc₁ hf.1 hf'.1).1 hp.1, hf'⟩,
      fun hp => ⟨(hb.orientation a b c a' b' c' ha hb' hc₁ hf.1 hf'.1).2 hp.1, hf⟩⟩
  have hk := hrep.isKeptPart hiR hiR' hcomp hcover fun a b c a' b' c' ha hb' hc₁ hf hf' =>
    ⟨fun hp => ⟨(hb.orientation a b c a' b' c' ha hb' hc₁ hf.1 hf'.1).1 hp.1, hf'⟩,
      fun hp => ⟨(hb.orientation a b c a' b' c' ha hb' hc₁ hf.1 hf'.1).2 hp.1, hf⟩⟩
  have hcell : ∀ x, ∃ t : (keptComplex (bandComplex K K₀ gA gR col (insert j₀ S))
      (bandComplex K' K₀' gA' gR' col (insert j₀ S)) iR iR').OrdTriangle,
      tri x = RelativeComplex.mapTriangle iR hk.strictMono_left hk.image_left_mem t ∧
        tri' x = RelativeComplex.mapTriangle iR' hk.strictMono_right hk.image_right_mem t := by
    intro x
    have himg : ({(tri x).1.1, (tri x).1.2.1, (tri x).1.2.2} : Finset (Fin n)).image q =
        ({(tri' x).1.1, (tri' x).1.2.1, (tri' x).1.2.2} : Finset (Fin n')).image q' := by
      have e₁ : (word x).map emb = walk T.toMap (T.base.1 (Sum.inl (tri x))) := hc.band.walk_eq x
      have e₂ : (word x).map emb' = walk T'.toMap (T'.base.1 (Sum.inl (tri' x))) :=
        hc'.band.walk_eq x
      rw [image_eq_walk T (tri x) q, image_eq_walk T' (tri' x) q', ← e₁, ← e₂, List.map_map,
        List.map_map]
      exact congrArg List.toFinset (List.map_congr_left fun y _ => (hemb y).1)
    obtain ⟨u, hu, hu'⟩ := exists_kept_image hcover himg
    obtain ⟨t, ht⟩ := RelativeComplex.exists_mapTriangle_eq
      (A := keptComplex (bandComplex K K₀ gA gR col
        (insert j₀ S)) (bandComplex K' K₀' gA' gR' col (insert j₀ S)) iR iR') iR hiR
      hk.image_left_mem (tri x) (s := u) ⟨hu ▸ (tri x).2.2.2, hu' ▸ (tri' x).2.2.2⟩ hu
    refine ⟨t, ht.symm, IsCoherent.ordTriangle_ext ?_⟩
    have htu : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin nR)) = u := by
      refine Finset.image_injective hiR.injective ?_
      rw [hu, ← ht]
      simp [RelativeComplex.mapTriangle]
    rw [← hu', ← htu]
    simp [RelativeComplex.mapTriangle]
  choose cellR hcl hcl' using hcell
  obtain rfl : tri = fun x =>
      RelativeComplex.mapTriangle iR hk.strictMono_left hk.image_left_mem (cellR x) := funext hcl
  obtain rfl : tri' = fun x =>
      RelativeComplex.mapTriangle iR' hk.strictMono_right hk.image_right_mem (cellR x) :=
    funext hcl'
  obtain ⟨hpm, hsq⟩ := IsBandSquare.of_closures hk₀ hk hc hc' hcl hcl' (p := id) strictMono_id
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (iK := id) strictMono_id
    (fun s hs => by
      rw [Finset.image_id]
      exact ⟨⟨hs.1.1, hs.1.2.imp_right fun ⟨i, hi, hr⟩ => ⟨i, Set.mem_insert_of_mem _ hi, hr⟩⟩,
        ⟨hs.2.1, hs.2.2.imp_right fun ⟨i, hi, hr⟩ => ⟨i, Set.mem_insert_of_mem _ hi, hr⟩⟩⟩)
    (fun _ => rfl) (fun _ => rfl)
    hcut hemb
  exact hsq.partialMap_comp_bandMap k hs Y r D π

end IsBandedReplacement

end TuraevViro.Surfaces
