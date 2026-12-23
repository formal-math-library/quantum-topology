import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Bordism.Higher.PBord

/-!
# The multi-simplicial spaces of framed tangles

For natural numbers `r`, `e`, `n` this file assembles the simplices of
`Canon.Tangle.Higher.TangSimplex` into the `(e+n)`-uple simplicial space `HigherTangle.Tang r e n`
of framed `n`-dimensional tangles in `ℝ^r × ℝ^e × ℝ^n`.  The first `e` simplicial directions are
directions in which a tangle cannot be cut, so that they only separate tangles from each other:
they deloop the space of tangles in `ℝ^r × ℝ^e × ℝ^n` with `n` simplicial directions.

It is the framed form of the Segal space of tangles that Calaque and Scheimbauer obtain by
fixing the vector space in which bordisms are embedded.  The transversality condition over the
intervals makes it globular, that is, a presentation of a higher category and not only of a
multiple category.  The strict Segal maps are bijections in every direction; like the space of
bordisms, it is not completed.

* Lurie's sketched `(∞,k)`-category `Tang_{k,N}` of framed `k`-dimensional tangles in the product
  of the disk of dimension `N - k` and `ℝ^k` is presented by the uncompleted space
  `Tang (N - k) 0 k`.
* The pointed flagged `(∞,n+k)`-category of framed `n`-dimensional tangles of codimension `k` of
  Ayala and Francis, where completeness is not asked either, is read as `Tang 0 k n` with the empty
  tangles as its point; their construction, by constructible bundles over stratified spaces, is
  not compared with this one.

## Main definitions

* `HigherTangle.Framing.restrict`: the restriction of a framing to an open part.
* `HigherTangle.TangSimplex.spatial f`, `HigherTangle.TangSimplex.reindex g`: the structure maps.
* `HigherTangle.Tang r e n`: the `(e+n)`-uple simplicial space of framed tangles.
-/

open CategoryTheory Opposite

open scoped Manifold ContDiff

namespace HigherTangle

open HigherBord

/-- The restriction of a framing of `M₀` to the part of `M₀` in an open set `U` of the ambient
manifold: the homotopy is restricted to the points of `M₀` in `U`. -/
def Framing.restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {τ : StableFraming I X W V} {c : ℕ} {M₀ : Set X} {P₀ : Submodule ℝ V}
    (F : Framing τ c M₀ P₀) {U : Set X} (hU : IsOpen U) : Framing τ c (M₀ ∩ U) P₀ where
  isSubmanifold x hx := (F.isSubmanifold x hx.1).imp fun G hG =>
    (isLocalEquationAt_inter_iff hU hx.2 G).mpr hG
  toFun x t := F.toFun ⟨x.1, x.2.1⟩ t
  continuous_toFun := F.continuous_toFun.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk fun p => p.1.2.1).prodMk
      continuous_snd)
  map_zero x := by
    rw [StableFraming.gaussPlane, tangentSpaceAt_inter_of_isOpen hU x.2.2]
    exact F.map_zero ⟨x.1, x.2.1⟩
  map_one x := F.map_one ⟨x.1, x.2.1⟩

namespace TangSimplex

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The spatial structure map induced by a map `f` of vertex sets: the family of bordisms is
pulled back along the map `|f|` of extended simplices, and the fibre over `s` of the new family,
which is the fibre over `|f| s` of the old one, keeps its framing. -/
noncomputable def spatial (f : Fin m.succ → Fin l.succ) (σ : TangSimplex r e n k l) :
    TangSimplex r e n k m where
  toPBordSimplex := σ.toPBordSimplex.spatial f
  framing s := σ.framing (ExtSimplex.map f s)
  continuous_framing := σ.continuous_framing.comp
    ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((ExtSimplex.continuous_map f).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk
          fun p => p.1.2).prodMk continuous_snd)

/-- The simplicial structure map induced by monotone maps `g i` of the index sets of the
intervals: the family of bordisms is cut down to the box spanned by the selected intervals, and
the framing of each fibre is restricted to the part of the fibre in that box. -/
noncomputable def reindex (g : ∀ i : Fin (e + n), Fin (k' i).succ →o Fin (k i).succ)
    (σ : TangSimplex r e n k l) : TangSimplex r e n k' l where
  toPBordSimplex := σ.toPBordSimplex.reindex g
  framing s := (σ.framing s).restrict
    (isOpen_setOf_mem_boxFamily r (fun i => (σ.I i).reindex (g i)) s)
  continuous_framing := σ.continuous_framing.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk fun p => p.1.2.1).prodMk
      continuous_snd)

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (σ : TangSimplex r e n k l) : σ.spatial id = σ :=
  TangSimplex.ext_framing (PBordSimplex.spatial_id _) fun s v _ _ t =>
    σ.framing_congr (ExtSimplex.map_id s) v _ _ t

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : TangSimplex r e n k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  TangSimplex.ext_framing (PBordSimplex.spatial_comp f g _) fun s v _ _ t =>
    σ.framing_congr (ExtSimplex.map_comp f g s) v _ _ t

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : TangSimplex r e n k l) : σ.reindex (fun _ => OrderHom.id) = σ :=
  TangSimplex.ext_framing (PBordSimplex.reindex_id _) fun _ _ _ _ _ => rfl

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin (e + n) → ℕ}
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin (e + n), Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : TangSimplex r e n k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) :=
  TangSimplex.ext_framing (PBordSimplex.reindex_comp g h _) fun _ _ _ _ _ => rfl

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1)) (σ : TangSimplex r e n k l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  TangSimplex.ext_framing (PBordSimplex.spatial_reindex f g _) fun _ _ _ _ _ => rfl

end TangSimplex

/-- The `(e+n)`-uple simplicial space of framed `n`-dimensional tangles in `ℝ^r × ℝ^e × ℝ^n`.
For `e = 0` it presents Lurie's higher category `Tang^V_{k,N}` for `V = ℝ^r`, `k = n` and
`N = r + n`.  Its level `(k_1, …, k_{e+n})` is the simplicial set whose `l`-simplices are the
smooth families over `|Δ^l|_e` of framed tangles with `k_i + 1` intervals in the `i`-th box
direction, the embedded bordisms of Calaque and Scheimbauer with a nullhomotopy of the Gauss map.
A map of `Δ` pulls the family back, with its framings, along the induced map of extended
simplices; a map of `Δ^(e+n)` selects intervals in each direction and keeps the part of the tangle
over the box that they span, with the restricted framing.

For `e = 0` the tangles of the level `(0, …, 0)` stand for the objects, the framed finite subsets
of `ℝ^r`, spread out over a box; those of the level `(1, 0, …, 0)` for the 1-morphisms, the framed
curves in `ℝ^r` times an interval, and so on; a tangle with three intervals in a direction has its
two parts and their composite as faces.  Over an interval of the `i`-th direction a tangle is a
submersion onto the coordinates from the `i`-th on, so that behind an index `0` the space is
essentially constant, as for an `n`-fold Segal space.  In the first `e` directions no tangle meets
an interval, so that a level with an index `0` among them contains only empty tangles: these
directions deloop.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: an (∞,d)-category is a d-fold Segal space up to Dwyer–Kan equivalence (completion is one): here cut tangles in boxes, essentially constant behind a 0 by the cut law of PBordSimplex; Segal laws are properties. V = ℝ^r ≅ disk; Tang r e n is B^e of Lurie's Tang_{n,r+e+n}, itself at e = 0. -/
noncomputable def Tang (r e n : ℕ) : (Fin (e + n) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => TangSimplex r e n (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (TangSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact TangSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact TangSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (TangSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (TangSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact TangSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (TangSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

end HigherTangle
