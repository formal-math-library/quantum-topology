import Canon.Lemmas.Tangle.Higher.TangInSimplex
import Canon.Tangle.Higher.Tang

/-!
# The higher category of framed tangles in a framed manifold

For a framed manifold `V` of dimension `n - k` the framed `k`-dimensional tangles in `V` form the
`(∞, k)`-category `Tang^V_{k,n}` of Lurie.  This file assembles the simplices of
`Canon.Tangle.Higher.TangInSimplex` into the `k`-uple simplicial space that presents it.  The
tangles in `ℝ^r` of `Canon.Tangle.Higher.Tang` are the case `V = ℝ^r` with its standard framing,
as the tests show.

## Main definitions

* `HigherTangle.TangInSimplex.spatial f`, `HigherTangle.TangInSimplex.reindex g`: the structure
  maps.
* `HigherTangle.TangIn τ k`: the `k`-uple simplicial space of framed tangles in `V`.
-/

open CategoryTheory Opposite

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]
  {τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))} {k l m : ℕ}
  {q q' : Fin (0 + k) → ℕ}

/-- The pullback of a family of tangles along the map of extended simplices induced by a map `f`
of vertex sets; the members keep their framings. -/
noncomputable def TangInSimplex.spatial (f : Fin m.succ → Fin l.succ)
    (σ : TangInSimplex τ k q l) : TangInSimplex τ k q m where
  I i := (σ.I i).spatial f
  M := paramMap f ⁻¹' σ.M
  subset_box _ hx := σ.subset_box _ hx
  isBounded := σ.isBounded.of_isClosed_subset isClosed_closure (closure_mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨paramMap f x, hx, rfl⟩))
  isClosed x hx hbox := paramMap_preimage_isClosed σ.isClosed f x hx hbox
  proper K hK hKc := paramMap_preimage_proper σ.proper f K hK hKc
  submersion x hx := by
    rw [← map_preimage_familyInChart (r := r)]
    refine (coordinatesAt_paramMap (r := r) f x.1 x ▸ σ.submersion _ hx).preimage_linear
      (Ambient.map r (0 + k) f) (by rw [finrank_ambient, finrank_ambient]; omega) (fun K hK y =>
        Ambient.exists_map_add f K (fun h hh => hK h hh) y) (fun K hK w hw => ?_)
      fun _ he => ExtSimplex.mem_simplexDirection_of_pushforward f he
    obtain ⟨e, he, hew⟩ := hK _ (ExtSimplex.pushforward_mem_simplexDirection f hw)
    refine ⟨(e.1, e.2.1, w), ?_, rfl⟩
    have h : Ambient.map r (0 + k) f (e.1, e.2.1, w) = e :=
      Prod.ext rfl (Prod.ext rfl hew.symm)
    exact h.symm ▸ he
  cut_submersive i j x hx h1 h2 := by
    rw [← map_preimage_familyInChart (r := r)]
    refine (coordinatesAt_paramMap (r := r) f x.1 x ▸
      σ.cut_submersive i j _ hx h1 h2).preimage_linear (Ambient.map r (0 + k) f)
        (by rw [finrank_ambient, finrank_ambient]; omega) (fun K hK y =>
          Ambient.exists_map_add f K (fun h hh => ?_) y) ?_
        fun _ he => ⟨trivial, ExtSimplex.mem_simplexDirection_of_pushforward f he.2⟩
    · obtain ⟨e, he, hew⟩ := hK (0, h) ⟨Submodule.mem_top, hh⟩
      exact ⟨e, he, congrArg Prod.snd hew⟩
    · rintro K hK ⟨u, w⟩ ⟨-, hw⟩
      obtain ⟨e, he, hew⟩ := hK (u, ExtSimplex.pushforward f w)
        ⟨Submodule.mem_top, ExtSimplex.pushforward_mem_simplexDirection f hw⟩
      refine ⟨(e.1, e.2.1, w), ?_, Prod.ext (congrArg Prod.fst hew :) rfl⟩
      have h : Ambient.map r (0 + k) f (e.1, e.2.1, w) = e :=
        Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd hew).symm)
      exact h.symm ▸ he
  framing s := σ.framing (ExtSimplex.map f s)
  continuous_framing := σ.continuous_framing.comp
    ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((ExtSimplex.continuous_map f).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk
          fun p => p.1.2).prodMk continuous_snd)

/-- The selection of intervals along monotone maps `g i`: the family is cut down to the boxes that
the selected intervals span, and the framings are restricted. -/
noncomputable def TangInSimplex.reindex
    (g : ∀ i : Fin (0 + k), Fin (q' i).succ →o Fin (q i).succ) (σ : TangInSimplex τ k q l) :
    TangInSimplex τ k q' l where
  I i := (σ.I i).reindex (g i)
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i)
  subset_box _ hx := hx.2
  isBounded := σ.isBounded.of_isClosed_subset isClosed_closure
    (closure_mono (Set.image_mono Set.inter_subset_left))
  isClosed x hx hbox := ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx)
    (boxFamily_reindex_subset σ.I g hbox), hbox⟩
  proper K hK hKc := by
    rw [Set.inter_assoc, Set.inter_eq_right.2 (Set.preimage_mono hK)]
    exact σ.proper K (hK.trans (boxFamily_reindex_subset σ.I g)) hKc
  submersion x hx := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r fun i => (σ.I i).reindex (g i)
    rw [familyInChart_inter_box x.1 σ.M _ hW]
    exact (σ.submersion x hx.1).inter_open hWo ((hW (_, x.2)).2 hx.2)
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r fun i => (σ.I i).reindex (g i)
    rw [familyInChart_inter_box x.1 σ.M _ hW]
    exact (σ.cut_submersive i (g i j) x hx.1 h1 h2).inter_open hWo ((hW (_, x.2)).2 hx.2)
  framing s := (σ.framing s).restrict (isOpen_member_box (fun i => (σ.I i).reindex (g i)) s)
  continuous_framing := σ.continuous_framing.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk fun p => p.1.2.1).prodMk
      continuous_snd)

/-- The pullback along the identity changes nothing. -/
theorem TangInSimplex.spatial_id (σ : TangInSimplex τ k q l) : σ.spatial id = σ :=
  TangInSimplex.ext_framing (funext fun i => IntSimplex.spatial_id (σ.I i))
    (Set.ext fun x => by simp [TangInSimplex.spatial, paramMap, ExtSimplex.map_id])
    fun s v _ _ t => σ.framing_congr (ExtSimplex.map_id s) v _ _ t

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem TangInSimplex.spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l' + 1)) (σ : TangInSimplex τ k q l') :
    σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  TangInSimplex.ext_framing (funext fun i => IntSimplex.spatial_comp f g (σ.I i))
    (Set.ext fun x => by simp [TangInSimplex.spatial, paramMap, ExtSimplex.map_comp])
    fun s v _ _ t => σ.framing_congr (ExtSimplex.map_comp f g s) v _ _ t

/-- Selecting all intervals changes nothing. -/
theorem TangInSimplex.reindex_id (σ : TangInSimplex τ k q l) :
    σ.reindex (fun _ => OrderHom.id) = σ :=
  TangInSimplex.ext_framing rfl
    (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, σ.subset_box _ h⟩⟩) fun _ _ _ _ _ => rfl

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem TangInSimplex.reindex_comp {q'' : Fin (0 + k) → ℕ}
    (g : ∀ i : Fin (0 + k), Fin (q' i + 1) →o Fin (q i + 1))
    (h : ∀ i : Fin (0 + k), Fin (q'' i + 1) →o Fin (q' i + 1)) (σ : TangInSimplex τ k q l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) :=
  TangInSimplex.ext_framing rfl
    (Set.ext fun _ => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, boxFamily_reindex_subset (fun i => (σ.I i).reindex (g i)) h hx.2⟩,
        hx.2⟩⟩) fun _ _ _ _ _ => rfl

/-- The two kinds of structure maps commute. -/
theorem TangInSimplex.spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin (0 + k), Fin (q' i + 1) →o Fin (q i + 1)) (σ : TangInSimplex τ k q l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  TangInSimplex.ext_framing rfl rfl fun _ _ _ _ _ => rfl

/-- The `(∞, k)`-category `Tang^V_{k,n}` of `k`-framed tangles in a framed manifold `V` of
dimension `r = n - k`, as a `k`-uple simplicial space.  Its level `(m_1, …, m_k)` is the
simplicial set of the smooth families over extended simplices of framed tangles in `V` cut over
`m_i + 1` intervals in the `i`-th direction.  The tangles of the level `(0, …, 0)` stand for the
objects, the compact framed submanifolds of `V`; those with two intervals in the first directions
up to the `j`-th and one in the others for the `j`-morphisms between their faces; for `j = k` the
simplicial sets are the spaces of `k`-morphisms.  A map of `Δ` pulls families back, and a map of
`Δ^k` selects intervals and cuts the tangles down to the boxes that they span.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: it is the sketch in Calaque–Scheimbauer's form, as `Tang` is for V = ℝ^r: an (∞,k)-category is presented by an uncompleted k-fold Segal space, here cut tangles in boxes, globular as cuts submerse onto later directions; Segal conditions are properties; n = r + k; V needs no Hausdorff axiom. -/
noncomputable def TangIn (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r)))
    (k : ℕ) : (Fin (0 + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj K :=
    { obj := fun L => TangInSimplex τ k (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (TangInSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact TangInSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact TangInSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (TangInSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (TangInSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact TangInSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (TangInSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

end HigherTangle
