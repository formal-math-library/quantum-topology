/-
Systems of fields on compact piecewise-linear manifolds.
-/
import Canon.StatementNotions.PLManifold

/-!
# Systems of fields

An `n`-dimensional system of fields assigns a set of fields to every compact piecewise-linear
manifold of dimension at most `n`.  Fields are pulled back along homeomorphisms, to the parts of a
disjoint union, to the boundary, to the pieces of a gluing along which they split, and to products
with an interval.  All these operations are instances of one relation `S.Restricts f x z`: the
field `x` on `X` can be pulled back along the map `f : Z → X`, with result `z`.

## Main definitions

* `PLBlob.IsProduct π`: `π` is a pinched product.
* `PLBlob.CollaringHomeo M`: the collaring homeomorphisms of `M`.
* `PLBlob.SystemOfFields n`: the systems of fields.
* `PLBlob.ExtendedIsotopic S`: extended isotopy of fields.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- Near the fibre over `y` the map `π` is the **iterated degeneracy map** `Δˡ → Δᵏ` of simplices
that `s` gives on the vertices, near its fibre over `b`: the maps `i` and `j` identify the
degeneracy map over a neighbourhood of `b` with `π` over a neighbourhood of `y`. -/
def IsDegeneracyAt {l : ℕ} {Y : Manifold k} {E : Manifold l} (π : E → Y) (y : Y)
    (s : Fin (l + 1) → Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))) : Prop :=
  ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (l + 1)) → E),
    IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
      ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})

/-- The map `π : E → Y` is a **pinched product**: the dimension of `E` is larger than that of `Y`,
and near every fibre `π` is an iterated degeneracy map `Δˡ → Δᵏ` of simplices. The pinched products
with an interval that lie in `Y × ℝ` and are pinched nowhere, or over the whole boundary of `Y`, are
exactly the regions between `0` and a function on `Y`: `PLBlob.isIntervalProduct_iff_isProduct`. The
projection of a pinched product is piecewise linear (`PLBlob.IsProduct.isPL`), and its fibres are
balls, of full dimension over interior points (`PLBlob.IsProduct.exists_isBall_fibre`).

See more: morrison-walker-blob-complex p.55 ; morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.57
Convention: `E` and `Y` may be any manifolds, since p.14 replaces balls with manifolds; over other manifolds than balls this includes twisted products like the Möbius band. "Locally" means over a neighbourhood of every point of `Y`, so `π` is PL and its fibres are balls, as p.55 notes. -/
def IsProduct {l : ℕ} {Y : Manifold k} {E : Manifold l} (π : E → Y) : Prop :=
  k < l ∧ ∀ y, ∃ (s : Fin (l + 1) →o Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))),
    Function.Surjective s ∧ IsDegeneracyAt π y s b

/-- A homeomorphism is **isotopic to the identity** relative to the boundary. Such an isotopy is a
piecewise-linear homeomorphism of `M × [0, 1]` that preserves the levels and is the identity at time
zero and over the boundary: `PLBlob.isIsotopicToId_iff_exists_levels`.  On a ball every
homeomorphism that fixes the boundary is isotopic to the identity:
`FurtherNotions.AlexanderTrick.isIsotopicToId`.

See more: morrison-walker-blob-complex p.57 -/
def IsIsotopicToId {M : Manifold k} (e : M.Homeo M) : Prop :=
  ∃ H : Icc (0 : ℝ) 1 → M.Homeo M,
    IsPL (fun p : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (H ⟨p.1.2, p.2.2⟩ ⟨p.1.1, p.2.1⟩ : M.carrier)) ∧
    (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = e x) ∧ ∀ t, ∀ x ∈ M.rim, H t x = x

/-- A **collaring homeomorphism** `M ∪ (Y × I) → M`: the collar `Y × I`, pinched over the boundary
of `Y`, is attached to `M` along a part `Y` of the boundary, its product structure extends to a
bicollar, and the homeomorphism is the identity outside the bicollar and on the rest of the
boundary, and preserves the fibres of the bicollar.  By
`PLBlob.CollaringHomeo.isIntervalProduct_proj` the collar is the region `0 ≤ t ≤ φ y` over `Y`,
where `φ` is zero exactly on the boundary of `Y`.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.57
Convention: the collar is pinched over the boundary of `Y`, as on p.57. The homeomorphism also fixes the boundary of `M` outside `Y`; p.16 asks this only outside the bicollar, which says the same unless the bicollar reaches the boundary of `M` a second time. -/
structure CollaringHomeo (M : Manifold (k + 1)) where
  /-- The collar `Y × I`. -/
  collar : Manifold (k + 1)
  /-- The disjoint union of `M` and the collar. -/
  sum : Manifold (k + 1)
  inl : M → sum
  inr : collar → sum
  isSum : Manifold.IsSum inl inr
  /-- The collar is glued to `M` along `Y`; the result is identified with `M`. -/
  glue : Gluing sum M
  /-- The inclusion of `Y` into the boundary of `M`. -/
  base : glue.seam → M.boundary
  inl_base : ∀ y, inl (M.incl (base y)) = sum.incl (glue.fst y)
  /-- The projection of the collar to `Y`. -/
  proj : collar → glue.seam
  isProduct_proj : IsProduct proj
  /-- The collar lies in `Y × ℝ`. -/
  exists_height : ∃ h : collar → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) h ∧ ∀ y, InjOn h (proj ⁻¹' {y})
  /-- The collar is pinched over the boundary of `Y`. -/
  subsingleton_proj : ∀ y ∈ glue.seam.rim, (proj ⁻¹' {y}).Subsingleton
  exists_inr_eq : ∀ y, ∃ e, inr e = sum.incl (glue.snd y) ∧ proj e = y
  /-- The other half of the bicollar. -/
  inner : Manifold (k + 1)
  innerIncl : inner → M
  isPL_innerIncl : IsPL innerIncl
  innerIncl_injective : Function.Injective innerIncl
  innerProj : inner → glue.seam
  isProduct_innerProj : IsProduct innerProj
  exists_innerHeight : ∃ h : inner → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) h ∧ ∀ y, InjOn h (innerProj ⁻¹' {y})
  subsingleton_innerProj : ∀ y ∈ glue.seam.rim, (innerProj ⁻¹' {y}).Subsingleton
  exists_innerIncl_eq : ∀ y, ∃ c, innerIncl c = M.incl (base y) ∧ innerProj c = y
  glue_boundary : ∀ b ∉ range base, glue.proj (inl (M.incl b)) = M.incl b
  glue_outside : ∀ m ∉ range innerIncl, glue.proj (inl m) = m
  glue_inner : ∀ c, ∃ c', glue.proj (inl (innerIncl c)) = innerIncl c' ∧
    innerProj c' = innerProj c
  glue_collar : ∀ e, ∃ c, glue.proj (inr e) = innerIncl c ∧ innerProj c = proj e

/-- An **`n`-dimensional system of fields in the category of sets**, on compact piecewise-linear
manifolds.  The source's functors `𝒞_k : ℳ_k → Set` are the functors of such systems, with the same
fields and the same maps, by `PLBlob.FieldFunctors.exists_fieldMaps_eq`: functors with natural
boundary restrictions, isomorphisms for disjoint unions, injective gluing maps that are surjective
up to isotopy and collaring, product maps, and a string locus for every field, where all these maps
are compatible.  They correspond to the systems whose restrictions are generated by these maps and
whose fields have string loci, by `PLBlob.SystemOfFields.bijOn_fieldMaps`.  The source's examples
are the continuous maps to a space, `PLBlob.exists_fieldFunctors_continuousMaps`, and labelled cell
complexes, `PLBlob.exists_fieldFunctors_cells`.  Gluing with corners is
`PLBlob.SystemOfFields.exists_gluing_corners`.

All structure maps are one relation, "`x` pulls back along `f` to `z`": fields can be pulled back
along homeomorphisms, to boundaries, to summands of disjoint unions, to the pieces of a gluing along
which they split, and to products with an interval.  A piece of `X` is a subset.  It need not be a
manifold, like the rest outside a ball (pp.20, 22); if it is one, the law on subsets follows from
the others, by `PLBlob.SystemOfFields.restricts_of_injective`.  Fields split along most small
perturbations of every cut.  This holds in all dimensions up to `n`, the top one included (p.15);
the proof on p.35 uses it for the fields on `n`-manifolds.

The source has fields in the dimensions up to `n` alone; here the manifolds of larger dimension have
none.  Its symmetric monoidal category `𝒮` is that of sets; linear combinations are taken afterwards
(p.20).  "Most small perturbations" means some arbitrarily small one, and the levels of a PL
function outside a meagre set.  Fields with a string locus (p.58, Alternative 2) split so, by
`PLBlob.exists_homeo_isTransverse` and `PLBlob.exists_finite_isTransverse_level`, and so do the
countable sets of points (`PLBlob.pointSets`).  Isotopies fix the boundary (p.57); the laws of
commuting are the strict associativity of p.53.

See more: morrison-walker-blob-complex p.52 ; morrison-walker-blob-complex p.53 ; morrison-walker-blob-complex p.58 ; morrison-walker-blob-complex p.14 ; morrison-walker-blob-complex p.15
Convention: no fields above dimension `n`; `𝒮` is sets. For PL maps `Restricts` unites the restriction maps of p.52, their composites and the product maps; they commute (p.53). Else junk. Products: pinched nowhere or on all `∂Y`. "Most" (p.15, also for `k = n`): all levels but a meagre set. In full: along PL maps `Restricts` unites the restriction maps of p.52, their composites and the product maps; elsewhere it is junk. Its laws make these commute (p.53). Products: pinched nowhere or over all of `∂Y`; the source's symmetric monoidal category `𝒮` is that of sets, and linear combinations are taken afterwards (p.20); no fields above dimension `n`; "most small perturbations" means some arbitrarily small one, and the levels of a PL function outside a meagre set, in all dimensions up to `n` (p.15); isotopies fix the boundary (p.57); the laws of commuting are the strict associativity of p.53. -/
structure SystemOfFields (n : ℕ) where
  /-- The fields on a manifold. -/
  Field : ∀ {k : ℕ}, Manifold k → Type
  /-- The field `x` on `X` can be pulled back along `f : Z → X`, with result `z`. -/
  Restricts : ∀ {k l : ℕ} {Z : Manifold l} {X : Manifold k}, (Z → X) → Field X → Field Z → Prop
  isEmpty_field : ∀ {k : ℕ} (X : Manifold k), n < k → IsEmpty (Field X)
  /-- The empty manifold has a field, and by the laws for disjoint unions it has only one. -/
  nonempty_field : ∀ {k : ℕ} (X : Manifold k), k ≤ n → IsEmpty X → Nonempty (Field X)
  restricts_id : ∀ {k : ℕ} {X : Manifold k} (x : Field X), Restricts id x x
  restricts_unique : ∀ {k l : ℕ} {Z : Manifold l} {X : Manifold k} {f : Z → X} {x z z'},
    Restricts f x z → Restricts f x z' → z = z'
  restricts_comp : ∀ {k l m : ℕ} {W : Manifold m} {Z : Manifold l} {X : Manifold k} {f : Z → X}
    {g : W → Z} {x z w}, Restricts f x z → Restricts g z w → Restricts (f ∘ g) x w
  restricts_of_comp : ∀ {k l m : ℕ} {W : Manifold m} {Z : Manifold l} {X : Manifold k} {f : Z → X}
    {g : W → Z} {x z w}, IsPL g → Restricts f x z → Restricts (f ∘ g) x w → Restricts g z w
  /-- Whether two fields agree on a part of `X` depends only on the part as a subset, not on the
  manifolds that are mapped onto it. -/
  restricts_of_range_eq : ∀ {k : ℕ} {Z W X : Manifold k} {f : Z → X} {g : W → X} {x x' z w},
    InjOn f Z.rimᶜ → range f = range g → Restricts g x w → Restricts g x' w → Restricts f x z →
      Restricts f x' z
  /-- Homeomorphisms. -/
  exists_restricts_homeo : ∀ {k : ℕ} {X Y : Manifold k} (e : Y.Homeo X) (x : Field X),
    ∃ y, Restricts e x y
  /-- Boundary restriction. -/
  exists_restricts_boundary : ∀ {k : ℕ} {X : Manifold (k + 1)} (x : Field X),
    ∃ b, Restricts X.incl x b
  /-- Disjoint unions. -/
  exists_restricts_summand : ∀ {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z},
    Manifold.IsSum i j → ∀ z : Field Z, ∃ x, Restricts i z x
  exists_sum : ∀ {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}, Manifold.IsSum i j →
    ∀ x y, ∃ z, Restricts i z x ∧ Restricts j z y
  restricts_sum : ∀ {k l : ℕ} {X Y Z : Manifold k} {W : Manifold l} {i : X → Z} {j : Y → Z}
    {f : Z → W} {w x y z}, Manifold.IsSum i j → Restricts i z x → Restricts j z y →
      Restricts (f ∘ i) w x → Restricts (f ∘ j) w y → Restricts f w z
  /-- Gluing. -/
  existsUnique_glue : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (x : Field X) (y),
    Restricts (X.incl ∘ g.fst) x y → Restricts (X.incl ∘ g.snd) x y → ∃! w, Restricts g.proj w x
  exists_restricts_seam : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w : Field W) (x),
    Restricts g.proj w x → ∃ y, Restricts (X.incl ∘ g.fst) x y
  /-- Gluing is compatible with pulling back, and the boundary value of the glued field depends only
  on that of the field that is glued. -/
  restricts_glue : ∀ {k l : ℕ} {X W : Manifold (k + 1)} {V : Manifold l} (g : Gluing X W)
    {f : W → V} {v w x}, Restricts g.proj w x → Restricts (f ∘ g.proj) v x → Restricts f v w
  restricts_boundary_glue : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {w w' x x' b c},
    Restricts g.proj w x → Restricts g.proj w' x' → Restricts X.incl x b → Restricts X.incl x' b →
      Restricts W.incl w c → Restricts W.incl w' c
  /-- Product fields on `Y × I`, pinched nowhere or over the whole boundary of `Y`: the function `h`
  shows that `E` lies in `Y × ℝ`. -/
  exists_productField : ∀ {k : ℕ} {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y}
    {h : E → ℝ}, k < n → IsProduct π → PL.IsPLMap 𝓘(ℝ, ℝ) h → (∀ y, InjOn h (π ⁻¹' {y})) →
      (∀ y ∈ Y.rim, (π ⁻¹' {y}).Nontrivial) ∨ (∀ y ∈ Y.rim, (π ⁻¹' {y}).Subsingleton) →
        ∀ y : Field Y, ∃ x, Restricts π y x
  /-- Splittings: a field splits along small perturbations of every cut. -/
  exists_splitting_near : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w : Field W)
    (ε : ℝ), 0 < ε → ∃ (e : W.Homeo W) (x : Field X), (∀ p, dist (e p) p < ε) ∧
      Restricts (e ∘ g.proj) w x
  /-- Splittings: a field splits along the levels of a piecewise-linear function outside a meagre
  set. -/
  exists_isMeagre_restricts_sublevel : ∀ {k : ℕ} {X : Manifold k} (h : X → ℝ),
    PL.IsPLMap 𝓘(ℝ, ℝ) h → ∀ x : Field X, ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T,
      ∀ (L : Manifold k) (i : L → X), IsPL i → Function.Injective i → range i = {p | h p ≤ t} →
        ∃ y, Restricts i x y
  /-- Gluing is surjective up to isotopies that fix the boundary and collar maps, for fields whose
  boundary splits. -/
  exists_eqvGen_glue : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w : Field W)
    (R : Manifold k) (r : R → X.boundary), IsPL r → Function.Injective r →
      range r = closure (range g.fst ∪ range g.snd)ᶜ →
        (∃ c, Restricts (g.proj ∘ X.incl ∘ r) w c) → ∃ w' x, Restricts g.proj w' x ∧
          Relation.EqvGen (fun u u' => (∃ e : W.Homeo W, IsIsotopicToId e ∧ Restricts e u' u) ∨
            ∃ (C : CollaringHomeo W) (y : Field C.glue.seam) (c : Field C.collar),
              Restricts (W.incl ∘ C.base) u y ∧ Restricts C.proj y c ∧
                Restricts (C.glue.proj ∘ C.inl) u' u ∧ Restricts (C.glue.proj ∘ C.inr) u' c) w w'

variable {n : ℕ} (S : SystemOfFields n)

/-- A **collar map** takes the field `x` to `x'`: under a collaring homeomorphism
`M ∪ (Y × I) → M` the field `x'` is `x` glued to the product field of the restriction of `x` to
`Y`. These are the source's maps, for the functors and gluing maps of `S`:
`PLBlob.SystemOfFields.isCollarImage_fieldMaps_iff`.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.57 -/
def IsCollarImage {M : Manifold (k + 1)} (x x' : S.Field M) : Prop :=
  ∃ (C : CollaringHomeo M) (y : S.Field C.glue.seam) (e : S.Field C.collar),
    S.Restricts (M.incl ∘ C.base) x y ∧ S.Restricts C.proj y e ∧
      S.Restricts (C.glue.proj ∘ C.inl) x' x ∧ S.Restricts (C.glue.proj ∘ C.inr) x' e

/-- **Extended isotopy** of fields: the equivalence relation that is generated by the isotopies
fixing the boundary and the collar maps. It is the source's relation on the fields of the functors
that `S` gives, by `PLBlob.SystemOfFields.extendedIsotopic_fieldMaps_iff`.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.57
Convention: the isotopies fix the boundary, as on p.57. -/
def ExtendedIsotopic {M : Manifold (k + 1)} : S.Field M → S.Field M → Prop :=
  Relation.EqvGen fun x x' =>
    (∃ e : M.Homeo M, IsIsotopicToId e ∧ S.Restricts e x' x) ∨ IsCollarImage S x x'

namespace SystemOfFields

theorem exists_glue {X W : Manifold (k + 1)} (g : Gluing X W) (x : S.Field X) (y)
    (h : S.Restricts (X.incl ∘ g.fst) x y) (h' : S.Restricts (X.incl ∘ g.snd) x y) :
    ∃ w, S.Restricts g.proj w x :=
  (S.existsUnique_glue g x y h h').exists

/-- The boundary value of a field. -/
def bd {X : Manifold (k + 1)} (x : S.Field X) : S.Field X.boundary :=
  (S.exists_restricts_boundary x).choose

theorem restricts_bd {X : Manifold (k + 1)} (x : S.Field X) : S.Restricts X.incl x (S.bd x) :=
  (S.exists_restricts_boundary x).choose_spec

theorem restricts_incl_iff {X : Manifold (k + 1)} {x : S.Field X} {b : S.Field X.boundary} :
    S.Restricts X.incl x b ↔ S.bd x = b :=
  ⟨fun h => S.restricts_unique (S.restricts_bd x) h, fun h => h ▸ S.restricts_bd x⟩

/-- The action of a homeomorphism on fields. -/
def map {X Y : Manifold k} (e : X.Homeo Y) (x : S.Field X) : S.Field Y :=
  (S.exists_restricts_homeo e.symm x).choose

theorem restricts_map_symm {X Y : Manifold k} (e : X.Homeo Y) (x : S.Field X) :
    S.Restricts e.symm x (S.map e x) :=
  (S.exists_restricts_homeo e.symm x).choose_spec

theorem restricts_map {X Y : Manifold k} (e : X.Homeo Y) (x : S.Field X) :
    S.Restricts e (S.map e x) x := by
  refine S.restricts_of_comp e.isPL (S.restricts_map_symm e x) ?_
  have : (e.symm ∘ e : X → X) = id := funext fun p => e.symm_apply_apply p
  exact this ▸ S.restricts_id x

theorem restricts_homeo_iff {X Y : Manifold k} {e : X.Homeo Y} {x : S.Field X} {y : S.Field Y} :
    S.Restricts e y x ↔ S.map e x = y := by
  refine ⟨fun h => S.restricts_unique (S.restricts_map_symm e x) ?_,
    fun h => h ▸ S.restricts_map e x⟩
  refine S.restricts_of_comp e.symm.isPL h ?_
  have : (e ∘ e.symm : Y → Y) = id := funext fun p => e.apply_symm_apply p
  exact this ▸ S.restricts_id y

@[simp] theorem map_refl {X : Manifold k} (x : S.Field X) : S.map (.refl _) x = x :=
  S.restricts_homeo_iff.1 (S.restricts_id x)

theorem map_trans {X Y Z : Manifold k} (e : X.Homeo Y) (e' : Y.Homeo Z) (x : S.Field X) :
    S.map (e.trans e') x = S.map e' (S.map e x) := by
  have h := S.restricts_comp (S.restricts_map e' _) (S.restricts_map e x)
  exact S.restricts_homeo_iff.1 h

theorem bd_map {X Y : Manifold (k + 1)} (e : X.Homeo Y) (x : S.Field X) :
    S.bd (S.map e x) = S.map e.boundary (S.bd x) := by
  have h := S.restricts_comp (S.restricts_map e x) (S.restricts_bd x)
  change S.Restricts (Y.incl ∘ e.boundary) _ _ at h
  exact (S.restricts_homeo_iff.1 (S.restricts_of_comp e.boundary.isPL (S.restricts_bd _) h)).symm

end SystemOfFields

end PLBlob

end
