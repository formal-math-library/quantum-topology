/-
A triangulation with a full end gives an extended surface.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.Triangulation.Purity
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Double

/-!
# Closing a triangulated surface with a full end

A `C¹` triangulation of a surface out of the empty manifold, full on its end and with the circles
of the end told apart by labels, is an extended surface whose marked points are the chosen
vertices.

## Main results

* `TuraevViro.Surfaces.eq_or_eq_or_eq_of_edges`: a vertex of the end is on two edges at most.
* `TuraevViro.Surfaces.exists_surfaceTriangulation`: the extended surface.
-/

open DefectTQFT BordismB AbstractSimplicialComplex Set Relation
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T₀ : TriangulationB (BordismB.ClosedOrientedManifold.empty 1).carrier}
  {T₁ : TriangulationB N.carrier}

/-- A vertex of a `C¹` triangulated closed oriented curve is on two edges at most. -/
theorem eq_or_eq_or_eq_of_edges (h₁ : T₁.IsOfClass (𝓡 1) 1) {u p q r : Fin T₁.numVertices}
    (hp : u ≠ p ∧ {u, p} ∈ T₁.faces) (hq : u ≠ q ∧ {u, q} ∈ T₁.faces)
    (hr : u ≠ r ∧ {u, r} ∈ T₁.faces) : p = q ∨ p = r ∨ q = r := by
  classical
  obtain ⟨oT, hoT⟩ := h₁.exists_orientation_isFundamental N.orientation (d := 0)
    finrank_euclideanSpace_fin
  have hle : Nat.card {s : T₁.Simplex 1 // {u} ⊆ s.1} ≤ 2 :=
    oT.natCard_cofaces_le_two (oT.isFundamentalCycle_singularChain_iff.2 hoT)
      ⟨{u}, T₁.singleton_mem u, Finset.card_singleton u⟩
  by_contra hcon
  push Not at hcon
  let e : ∀ x, u ≠ x ∧ {u, x} ∈ T₁.faces →
      {s : T₁.Simplex 1 // {u} ⊆ s.1} := fun x hx =>
    ⟨⟨{u, x}, hx.2, Finset.card_pair hx.1⟩, by simp⟩
  have hinj : ∀ x y hx hy, e x hx = e y hy → x = y := fun x y hx hy h => by
    have h' : ({u, x} : Finset _) = {u, y} := congrArg (fun z => z.1.1) h
    have hm : x ∈ ({u, y} : Finset _) := h' ▸ by simp
    simpa [hx.1.symm] using hm
  have : 3 ≤ Nat.card {s : T₁.Simplex 1 // {u} ⊆ s.1} := by
    let f : Fin 3 → {s : T₁.Simplex 1 // {u} ⊆ s.1} := ![e p hp, e q hq, e r hr]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (have h := hinj _ _ (by assumption) (by assumption) hij; simp_all)
    simpa using Nat.card_le_card_of_injective f hf
  omega

variable (A : FullEndsTriangulation S T₀ T₁)

/-- A free dart is an edge of the end. -/
theorem exists_of_isFree {d : A.T.complex.toPreAbstractSimplicialComplex.Dart}
    (hd : IsFree (positive A) d) :
    ∃ u x, d.1 = (A.ι₁ u, A.ι₁ x) ∧ u ≠ x ∧ {u, x} ∈ T₁.faces := by
  by_cases h : d.1.1 ∈ range A.ι₁ ∧ d.1.2 ∈ range A.ι₁
  · obtain ⟨⟨u, hu⟩, x, hx⟩ := h
    refine ⟨u, x, Prod.ext hu.symm hx.symm, fun e => d.2.1 (by rw [← hu, ← hx, e]), ?_⟩
    refine (A.mem_iff₁ _).1 ?_
    rw [Finset.image_insert, Finset.image_singleton, hu, hx]
    exact d.2.2
  · obtain ⟨c, hc⟩ := exists_mem_of_edge A d.2.1 d.2.2 h
    exact absurd hc (hd c)

/-- The triangulation has no simplex above the triangles. -/
theorem card_le_three {s : Finset (Fin A.T.numVertices)} (hs : s ∈ A.T.faces) : s.card ≤ 3 := by
  obtain ⟨X, _, _, _, _, _, _, -, C, g₁, -, -, hg₁, -, -, -, -, hiff, -⟩ := exists_double A
  have h := C.card_le_of_chartedSpace (n := 2) ((hiff s).2 hs)
  rwa [Finset.card_image_of_injective _ hg₁] at h

/-- Every simplex is in a triangle. -/
theorem exists_triangle {s : Finset (Fin A.T.numVertices)} (hs : s ∈ A.T.faces) :
    ∃ t ∈ A.T.faces, t.card = 3 ∧ s ⊆ t := by
  obtain ⟨t, ht, htc, hst⟩ := A.isOfClass.exists_top_containing hs
  exact ⟨t, ht, htc.trans (by rw [finrank_euclideanSpace_fin]), hst⟩

/-- The positive orderings orient the complex coherently. -/
theorem isCoherent (h₁ : T₁.IsOfClass (𝓡 1) 1) :
    IsCoherent A.T.complex.toPreAbstractSimplicialComplex (positive A) := by
  have oneSided : ∀ d : A.T.complex.toPreAbstractSimplicialComplex.Dart,
      IsFree (positive A) d → ¬ IsFree (positive A) d.swap := fun d hd hd' => by
    obtain ⟨t, ht, htc, hdt⟩ := exists_triangle A d.2.2
    obtain ⟨c, hct, hc⟩ : ∃ c ∈ t, c ∉ ({d.1.1, d.1.2} : Finset _) := by
      by_contra! h
      have := Finset.card_le_card (show t ⊆ {d.1.1, d.1.2} from h)
      rw [Finset.card_pair d.2.1] at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hf : {d.1.1, d.1.2, c} ∈ A.T.faces := by
      refine A.T.down_closed t ht _ ?_ (Finset.insert_nonempty _ _)
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hdt (by simp), hdt (by simp), hct⟩
    rcases (positive_triangle A d.2.1 (Ne.symm hc.1) (Ne.symm hc.2) hf).1 with hp | hp
    · exact hd c hp
    · obtain ⟨h1, h2, h3, h4⟩ := triangle_of_positive A hp
      have hp' := ((positive_triangle A h1 h2 h3 h4).2 hp).1
      obtain ⟨h1, h2, h3, h4⟩ := triangle_of_positive A hp'
      exact hd' c ((positive_triangle A h1 h2 h3 h4).2 hp').1
  refine {
    rotate := fun a b c h => ?_
    triangle := fun a b c h => triangle_of_positive A h
    positive := fun a b c h1 h2 h3 h4 => (positive_triangle A h1 h2 h3 h4).1
    asymm := fun a b c h => ?_
    unique := fun a b c c' h h' => positive_unique A h h'
    oneSided := oneSided
    twoFree := fun d d' e hd hd' he hdd hed => ?_
    card_le_three := fun s hs => card_le_three A hs
    dart_at := fun x => ?_
    joined := fun w F hF s t hs ht hs3 ht3 hws hwt => joined A w F hF hs ht hs3 ht3 hws hwt }
  · obtain ⟨h1, h2, h3, h4⟩ := triangle_of_positive A h
    exact ((positive_triangle A h1 h2 h3 h4).2 h).1
  · obtain ⟨h1, h2, h3, h4⟩ := triangle_of_positive A h
    exact ((positive_triangle A h1 h2 h3 h4).2 h).2
  · obtain ⟨u, p, hp, hup⟩ := exists_of_isFree A hd
    obtain ⟨u', q, hq, huq⟩ := exists_of_isFree A hd'
    obtain ⟨r, u'', hr, hru⟩ := exists_of_isFree A he
    have hu' : u' = u := A.strictMono₁.injective (by
      rw [hp, hq] at hdd
      exact hdd.symm)
    have hu'' : u'' = u := A.strictMono₁.injective (by
      rw [hp, hr] at hed
      exact hed)
    rw [hu'] at hq huq
    rw [hu''] at hr hru
    have hne : ∀ {f : A.T.complex.toPreAbstractSimplicialComplex.Dart} {y},
        IsFree (positive A) f → f.1 = (A.ι₁ u, A.ι₁ y) → y ≠ r := fun {f y} hf hfy hyr => by
      have : e = f.swap := Subtype.ext (by
        simp only [PreAbstractSimplicialComplex.Dart.swap, hr, hfy, hyr])
      exact oneSided f hf (this ▸ he)
    rcases eq_or_eq_or_eq_of_edges h₁ hup huq
      ⟨hru.1.symm, Finset.pair_comm r u ▸ hru.2⟩ with h | h | h
    · exact Subtype.ext (hp.trans (h ▸ hq.symm))
    · exact absurd h (hne hd hp)
    · exact absurd h (hne hd' hq)
  · obtain ⟨t, ht, htc, hxt⟩ := exists_triangle A (A.T.singleton_mem x)
    obtain ⟨y, hyt, hyx⟩ := Finset.exists_mem_ne (s := t) (by omega) x
    exact ⟨⟨(x, y), hyx.symm, A.T.down_closed t ht _
      (Finset.insert_subset (hxt (Finset.mem_singleton_self x)) (Finset.singleton_subset_iff.2 hyt))
      (Finset.insert_nonempty _ _)⟩, rfl⟩

/-- Every triangle has a positive ordering. -/
theorem isSmoothlyOrientable : A.T.IsSmoothlyOrientable S.orientation id 2 := by
  intro s hs
  refine ⟨card_le_three A hs, fun h3 => ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  rcases (positive_triangle A hab hac hbc hs).1 with h | h
  · exact ⟨_, RTDefect.image_vecCons_three a b c, h⟩
  · exact ⟨_, (RTDefect.image_vecCons_three a c b).trans (by rw [Finset.pair_comm c b]), h⟩

/-- **The extended surface of a triangulation with a full end.**  The labels `col` tell the
circles of the end apart and `mk j` is the marked vertex of the circle `j`. -/
theorem exists_surfaceTriangulation (h₁ : T₁.IsOfClass (𝓡 1) 1) {ι : Type} {p : ι → N.carrier}
    (col : Fin T₁.numVertices → ι) (mk : ι → Fin T₁.numVertices) (hmk : ∀ j, col (mk j) = j)
    (hp : ∀ j, T₁.simplex {mk j} = {p j})
    (hadj : ∀ u x, {u, x} ∈ T₁.faces → col u = col x)
    (hconn : ∀ u x, col u = col x → ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x) :
    ∃ T : SurfaceTriangulation false S p, T.triangulation = A.T := by
  classical
  have hcoh := isCoherent A h₁
  set K := A.T.complex.toPreAbstractSimplicialComplex
  let Free := {d : K.Dart // IsFree (positive A) d}
  choose st en hend using fun d : Free => exists_of_isFree A d.2
  let L : Free → ι := fun d => col (st d)
  have hst : ∀ (d : Free) u, d.1.1.1 = A.ι₁ u → st d = u := fun d u h =>
    A.strictMono₁.injective (by rw [← h, (hend d).1])
  have hlabel : ∀ d e : Free, d.1.1.2 = e.1.1.1 → L d = L e := fun d e h => by
    have : st e = en d := hst e _ (by rw [← h, (hend d).1])
    simp only [L, this, hadj _ _ (hend d).2.2]
  -- a free dart starts at every vertex of the end
  have hout : ∀ u, ∃ d : Free, d.1.1.1 = A.ι₁ u := fun u => by
    obtain ⟨e, he, hec, hue⟩ := h₁.exists_top_containing (T₁.singleton_mem u)
    rw [finrank_euclideanSpace_fin] at hec
    obtain ⟨x, hxe, hxu⟩ := Finset.exists_mem_ne (s := e) (by omega) u
    have hux : {u, x} ∈ T₁.faces := T₁.down_closed e he _
      (Finset.insert_subset (hue (Finset.mem_singleton_self u)) (Finset.singleton_subset_iff.2 hxe))
      (Finset.insert_nonempty _ _)
    let d : K.Dart := ⟨(A.ι₁ u, A.ι₁ x), A.strictMono₁.injective.ne hxu.symm, by
      have := (A.mem_iff₁ _).2 hux
      rwa [Finset.image_insert, Finset.image_singleton] at this⟩
    rcases isFree_or_of_end A hxu.symm d rfl with hd | hd
    · exact ⟨⟨d, hd⟩, rfl⟩
    · obtain ⟨f, hf, hf'⟩ := (hcoh.existsUnique_free_out hd).1
      exact ⟨⟨f, hf⟩, hf'⟩
  choose out hout using hout
  have hchain : ∀ u x, ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x →
      EqvGen (fun a b : Free => a.1.1.2 = b.1.1.1) (out u) (out x) := by
    intro u x h
    induction h with
    | refl => exact .refl _
    | @tail y z _ hyz ih =>
      refine ih.trans _ _ _ ?_
      by_cases he : y = z
      · exact he ▸ .refl _
      let d : K.Dart := ⟨(A.ι₁ y, A.ι₁ z), A.strictMono₁.injective.ne he, by
        have := (A.mem_iff₁ _).2 hyz
        rwa [Finset.image_insert, Finset.image_singleton] at this⟩
      rcases isFree_or_of_end A he d rfl with hd | hd
      · have : (⟨d, hd⟩ : Free) = out y :=
          Subtype.ext (hcoh.freeUnique _ _ hd (out y).2 (hout y).symm)
        exact .rel _ _ (by rw [← this, hout])
      · have : (⟨d.swap, hd⟩ : Free) = out z :=
          Subtype.ext (hcoh.freeUnique _ _ hd (out z).2 (hout z).symm)
        exact (EqvGen.rel _ _ (by rw [← this, hout]; rfl)).symm
  have hself : ∀ d : Free, out (st d) = d := fun d =>
    Subtype.ext (hcoh.freeUnique _ _ (out _).2 d.2 (by rw [hout, (hend d).1]))
  obtain ⟨D⟩ := hcoh.nonempty_discClosure (v := fun j => A.ι₁ (mk j)) L hlabel
    (fun d e h => hself d ▸ hself e ▸ hchain _ _ (hconn _ _ h))
    (fun j => ⟨out (mk j), (congrArg col (hst _ _ (hout (mk j)))).trans (hmk j), hout _⟩)
  refine ⟨⟨A.T, isSmoothlyOrientable A, fun j => A.ι₁ (mk j), fun j => ?_, D⟩, rfl⟩
  have hw : (Pi.single (mk j) 1 : Fin T₁.numVertices → ℝ) ∈ closedFace {mk j} :=
    single_mem_closedFace (Finset.mem_singleton_self _)
  let y₀ : T₁.complex.stdRealization :=
    ⟨_, closedFace_subset_realization T₁.complex (T₁.singleton_mem (mk j)) hw⟩
  have hx : T₁.toHomeomorph y₀ = p j := eq_of_mem_singleton (hp j ▸ ⟨y₀, hw, rfl⟩)
  have he := congrArg (fun t => S.outCollar (t, p j)) (DefectTQFT.halfLineMk_zero_eq
    (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, hyr⟩, hy, rfl⟩
    simp only [mem_preimage] at hy
    show A.T.toHomeomorph ⟨y, hyr⟩ = _
    rw [A.apply₁ y₀ ⟨y, hyr⟩ fun v => ?_, hx]
    · exact he
    show y (A.ι₁ v) = (Pi.single (mk j) 1 : Fin T₁.numVertices → ℝ) v
    rcases eq_or_ne v (mk j) with rfl | h
    · have h1 := hy.1.2
      rw [Pi.single_eq_same]
      rwa [Finset.sum_eq_single (A.ι₁ (mk j)) (fun b _ hb => hy.2 b (by simpa using hb))
        (by simp)] at h1
    · rw [Pi.single_eq_of_ne h]
      exact hy.2 _ (by simpa using A.strictMono₁.injective.ne h)
  · rintro _ rfl
    have hw' : (Pi.single (A.ι₁ (mk j)) 1 : Fin A.T.numVertices → ℝ) ∈
        closedFace {A.ι₁ (mk j)} := single_mem_closedFace (Finset.mem_singleton_self _)
    refine ⟨⟨_, closedFace_subset_realization A.T.complex (A.T.singleton_mem _) hw'⟩, hw', ?_⟩
    rw [A.apply₁ y₀ _ fun v => ?_, hx]
    · exact he
    show (Pi.single (A.ι₁ (mk j)) 1 : Fin A.T.numVertices → ℝ) (A.ι₁ v) =
      (Pi.single (mk j) 1 : Fin T₁.numVertices → ℝ) v
    simp [Pi.single_apply, A.strictMono₁.injective.eq_iff]

end TuraevViro.Surfaces

end
