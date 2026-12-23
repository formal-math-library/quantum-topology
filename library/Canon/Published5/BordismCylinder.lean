import Canon.Bordism.Higher.Gamma
import Canon.HigherCat.Truncation
import Canon.Lemmas.Bordism.Higher.StabilisationMap

/-!
# Cylinders of bordisms

The product of an `n`-dimensional bordism with an open interval is an `(n + 1)`-dimensional
bordism, and its product with the open cube `(0, 1)^c` is one of dimension `n + c`.  A product is
cut as its factor is; in the new directions nothing is cut off, and all the intervals there are the
unit interval.  In this way the multi-simplicial space of `n`-dimensional bordisms maps to the
truncation of that of `(n + c)`-dimensional bordisms, compatibly with disjoint unions.

## Main definitions

* `Published5.cylinder c p`: the product with `(0, 1)^c` of a tuple `p` of disjoint bordisms.
* `Published5.cylinderMap n d c`: the map of `Γ`-objects, from the `n`-dimensional bordisms to the
  truncation of the `(n + c)`-dimensional ones, that sends a bordism to its cylinder.
-/

open CategoryTheory HigherBord HigherCat

namespace Published5

variable {n d l m m' : ℕ} (c : ℕ)

/-- The product `M × (0, 1)^c` of a subset `M` of `ℝ^∞ × ℝ^d × |Δ^l|_e` with the open unit cube,
whose coordinates are `c` new last box coordinates. -/
def timesCube (M : Set (TotalInf d l)) : Set (TotalInf (d + c) l) :=
  {x | (x.1, fun i => x.2.1 (Fin.castAdd c i), x.2.2) ∈ M ∧
    ∀ j : Fin c, x.2.1 (Fin.natAdd d j) ∈ Set.Ioo (0 : ℝ) 1}

section Intervals

variable {k k' : Fin (d + c) → ℕ}

/-- The intervals `I` in the first `d` box directions and copies of the unit interval in `c` new
last directions. -/
def withUnitIntervals (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l) (i : Fin (d + c)) :
    IntSimplex (k i) l :=
  Fin.addCases (motive := fun i => IntSimplex (k i) l) I (fun _ => IntSimplex.unit _ l) i

@[simp]
theorem withUnitIntervals_castAdd (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l)
    (i : Fin d) : withUnitIntervals c I (Fin.castAdd c i) = I i :=
  Fin.addCases_left i

@[simp]
theorem withUnitIntervals_natAdd (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l)
    (j : Fin c) : withUnitIntervals c I (Fin.natAdd d j) = IntSimplex.unit _ l :=
  Fin.addCases_right j

/-- Adding unit intervals commutes with restriction along a map of vertex sets. -/
theorem withUnitIntervals_spatial (f : Fin (m' + 1) → Fin (l + 1))
    (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l) :
    withUnitIntervals c (k := k) (fun i => (I i).spatial f) =
      fun i => (withUnitIntervals c I i).spatial f := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [withUnitIntervals_castAdd]
  | right j =>
    simp only [withUnitIntervals_natAdd]
    rfl

/-- Adding unit intervals commutes with the selection of intervals. -/
theorem withUnitIntervals_reindex (g : ∀ i : Fin (d + c), Fin (k' i + 1) →o Fin (k i + 1))
    (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l) :
    withUnitIntervals c (k := k') (fun i => (I i).reindex (g (Fin.castAdd c i))) =
      fun i => (withUnitIntervals c I i).reindex (g i) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [withUnitIntervals_castAdd]
  | right j =>
    simp only [withUnitIntervals_natAdd]
    rfl

/-- The boxes spanned by intervals and unit intervals are the products of the boxes spanned by the
intervals with the open unit cube. -/
theorem mem_boxFamily_withUnitIntervals (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l)
    (q : (Fin (d + c) → ℝ) × ExtSimplex l) :
    q ∈ boxFamily (withUnitIntervals c I) ↔
      ((fun i => q.1 (Fin.castAdd c i), q.2) : (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily I ∧
        ∀ j : Fin c, q.1 (Fin.natAdd d j) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd c i),
      fun j => by simpa [IntSimplex.unit] using h (Fin.natAdd d j)⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right j => simpa [IntSimplex.unit] using h2 j

end Intervals

/-- One more unit interval. -/
theorem prodIntervals_withUnitIntervals {k : Fin (d + c + 1) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd (c + 1) i)) l) :
    prodIntervals (withUnitIntervals (k := fun i => k i.castSucc) c I) =
      withUnitIntervals (k := k) (c + 1) I := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    exact (prodIntervals_last _).trans
      (withUnitIntervals_natAdd (k := k) (c + 1) I (Fin.last c)).symm
  | cast i =>
    refine (prodIntervals_castSucc _ i).trans ?_
    induction i using Fin.addCases with
    | left i =>
      exact (withUnitIntervals_castAdd (k := fun i => k i.castSucc) c I i).trans
        (withUnitIntervals_castAdd (k := k) (c + 1) I i).symm
    | right j =>
      exact (withUnitIntervals_natAdd (k := fun i => k i.castSucc) c I j).trans
        (withUnitIntervals_natAdd (k := k) (c + 1) I j.castSucc).symm

/-- One more factor `(0, 1)`. -/
theorem toInf_image_prodInterval {r : ℕ} {M : Set (Total r (d + c) l)} {N : Set (TotalInf d l)}
    (h : Total.toInf '' M = timesCube c N) :
    Total.toInf '' Total.prodInterval M = timesCube (c + 1) N := by
  ext x
  have hx : x ∈ timesCube (c + 1) N ↔
      ((x.1, fun i => x.2.1 i.castSucc, x.2.2) : TotalInf (d + c) l) ∈ timesCube c N ∧
        x.2.1 (Fin.last (d + c)) ∈ Set.Ioo (0 : ℝ) 1 :=
    (and_congr_right fun _ => Fin.forall_fin_succ').trans and_assoc.symm
  rw [hx, ← h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨_, hy.1, rfl⟩, hy.2⟩
  · rintro ⟨⟨y, hy, hyx⟩, hx⟩
    have h1 : extendZero r y.1 = x.1 := congrArg Prod.fst hyx
    have h2 : y.2 = (fun i => x.2.1 i.castSucc, x.2.2) := congrArg Prod.snd hyx
    refine ⟨(y.1, x.2), ⟨?_, hx⟩, Prod.ext h1 rfl⟩
    change (y.1, fun i => x.2.1 i.castSucc, x.2.2) ∈ M
    rwa [← h2]

/-- The product of a family of bordisms with the open cube is a family of bordisms. -/
theorem exists_timesCube {r : ℕ} : ∀ (c : ℕ) {k : Fin (d + c) → ℕ}
    (σ : PBordSimplex r n d (fun i => k (Fin.castAdd c i)) l),
    ∃ τ : PBordSimplex r (n + c) (d + c) k l, τ.I = withUnitIntervals c σ.I ∧
      Total.toInf '' τ.M = timesCube c (Total.toInf '' σ.M)
  | 0, k, σ => by
    refine ⟨σ, funext fun i => (withUnitIntervals_castAdd 0 (k := k) σ.I i).symm, ?_⟩
    ext x
    exact (and_iff_left fun j => j.elim0).symm
  | c + 1, k, σ => by
    obtain ⟨τ, hI, hM⟩ := exists_timesCube c (k := fun i => k i.castSucc) σ
    refine ⟨τ.prodInterval, ?_, toInf_image_prodInterval c hM⟩
    rw [PBordSimplex.prodInterval_I, hI]
    exact prodIntervals_withUnitIntervals c σ.I

section Cylinder

variable {k k' : Fin (d + c) → ℕ}

/-- The products of disjoint bordisms with the open cube are disjoint bordisms. -/
theorem isPBordTuple_timesCube {I : ∀ i : Fin d, IntSimplex (k (Fin.castAdd c i)) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple (k := fun i => k (Fin.castAdd c i)) n I M) :
    IsPBordTuple (k := k) (n + c) (withUnitIntervals c I) fun β => timesCube c (M β) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := h
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hββ') hx.1 hx'.1⟩
  obtain ⟨σ, rfl, hM⟩ := h β
  simp only [← hM]
  exact exists_timesCube c σ

/-- The **cylinder** of a tuple of disjoint `n`-dimensional bordisms: the tuple of their products
with the open cube `(0, 1)^c`, which are `(n + c)`-dimensional.  Its intervals are the given ones
and, in the `c` new directions, copies of the unit interval. -/
def cylinder (p : StablePBordTuple n d m (fun i => k (Fin.castAdd c i)) l) :
    StablePBordTuple (n + c) (d + c) m k l :=
  ⟨(withUnitIntervals c p.1.1, fun β => timesCube c (p.1.2 β)), isPBordTuple_timesCube c p.2⟩

/-- Cylinders commute with the spatial structure maps. -/
theorem cylinder_spatial (f : Fin (m' + 1) → Fin (l + 1))
    (p : StablePBordTuple n d m (fun i => k (Fin.castAdd c i)) l) :
    cylinder c (k := k) (p.spatial f) = (cylinder c p).spatial f :=
  Subtype.ext (Prod.ext (withUnitIntervals_spatial c f p.1.1) rfl)

/-- Cylinders commute with the selection of intervals. -/
theorem cylinder_reindex (g : ∀ i : Fin (d + c), Fin (k' i + 1) →o Fin (k i + 1))
    (p : StablePBordTuple n d m (fun i => k (Fin.castAdd c i)) l) :
    cylinder c (k := k') (p.reindex fun i => g (Fin.castAdd c i)) = (cylinder c p).reindex g := by
  refine Subtype.ext (Prod.ext (withUnitIntervals_reindex c g p.1.1)
    (funext fun β => Set.ext fun x => ?_))
  have h := mem_boxFamily_withUnitIntervals c (k := k')
    (fun i => (p.1.1 i).reindex (g (Fin.castAdd c i))) x.2
  rw [withUnitIntervals_reindex] at h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h.2 ⟨h2, h3⟩⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, (h.1 h2).1⟩, h3⟩

/-- Cylinders commute with unions. -/
theorem cylinder_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple n d m (fun i => k (Fin.castAdd c i)) l) :
    cylinder c (k := k) (p.gamma f) = (cylinder c p).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun x => ?_))
  simp only [cylinder, StablePBordTuple.gamma, timesCube, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_and_right]

end Cylinder

/-- A tuple of bordisms of the level `K`, seen at the first entries of the level `(K, 0, …, 0)`,
which are those of `K`. -/
def atTruncation {K : Fin d → SimplexCategory} (p : StablePBordTuple n d m (fun i => (K i).len) l) :
    StablePBordTuple n d m (fun i => ((appendZeroFunctor d c).obj K (Fin.castAdd c i)).len) l :=
  p.reindex fun i => ((eqToHom (appendZeroFunctor_comp_eval_castAdd d c i)).app K).toOrderHom

/-- The map of `Γ`-objects from the `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d` to the
truncation of the `(n + c)`-dimensional bordisms embedded in `ℝ^∞ × ℝ^(d+c)` that sends a bordism
`M` with the intervals `I` to the **cylinder** `M × (0, 1)^c` with the intervals `I` and, in each of
the `c` new directions, the unit interval.

See more: calaque-scheimbauer-infinity-n-cobordisms p.73
Convention: any number `d` of cutting directions, the source's case being `d = n`, and all tuples of disjoint bordisms at once; the value at `⟨1⟩` is the map of the spaces of bordisms. -/
def cylinderMap (n d c : ℕ) :
    PBordGamma n d ⟶ PBordGamma (n + c) (d + c) ⋙ NUpleSimplicialSpace.truncation d c where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => cylinder c
            (k := fun i => ((appendZeroFunctor d c).obj K.unop i).len) (atTruncation c p)
          naturality := fun L L' f => by
            ext p : 3
            exact cylinder_spatial (k := fun i => ((appendZeroFunctor d c).obj K.unop i).len) c
              f.unop.toOrderHom (atTruncation c p) }
      naturality := fun K K' g => by
        ext L p : 4
        refine Eq.trans (congrArg (cylinder c) ?_) (cylinder_reindex c
          (fun i => ((appendZeroFunctor d c).map g.unop i).toOrderHom) (atTruncation c p))
        refine (StablePBordTuple.reindex_comp _ _ _).trans
          (Eq.trans ?_ (StablePBordTuple.reindex_comp _ _ _).symm)
        exact congrArg (fun e => StablePBordTuple.reindex e p) (funext fun i =>
          congrArg SimplexCategory.Hom.toOrderHom
            ((eqToHom (appendZeroFunctor_comp_eval_castAdd d c i)).naturality g.unop).symm) }
  naturality m m' f := by
    ext K L p : 6
    exact (congrArg (cylinder c) (StablePBordTuple.gamma_reindex f.hom.toFun _ p).symm).trans
      (cylinder_gamma c (k := fun i => ((appendZeroFunctor d c).obj K.unop i).len) f.hom.toFun
        (atTruncation c p))

end Published5
