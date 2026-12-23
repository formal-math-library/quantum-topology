import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Published2.SimplicialPair.RelativeChains
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Tests for the simplicial chain complex of a pair

The relative chains are free on the simplices outside the subcomplex, and the differential of such
a simplex is the alternating sum of its faces, those in the subcomplex being zero. With coefficients
in the field with two elements the differential sends a triangle of a triangulated surface to the
sum of its interior edges. Then come the agreement with the complex that the library uses for
relative fundamental classes, the two extreme cases, an edge modulo its ends and modulo one of them,
and two triangles modulo their boundary.
-/

namespace Published2.SimplicialPairSanity

universe u v

open Published2.SimplicialPair

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
  (L : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- The class of a `q`-simplex of `K` in the relative `q`-chains of `(K, L)`. -/
noncomputable def cls {K : AbstractSimplicialComplex V} {q : ℕ} (s : K.Simplex q) :
    (relativeChainComplex K L R).X q :=
  Submodule.Quotient.mk (p := subcomplexChains K L R q) (Finsupp.single s (1 : R))

/-- The relative `q`-chains of `(K, L)` are the free module on the `q`-simplices of `K` that do not
lie in `L`; the simplices of `L` are zero. -/
theorem exists_equiv (q : ℕ) :
    ∃ e : (relativeChainComplex K L R).X q ≃ₗ[R] ({s : K.Simplex q // s.vertices ∉ L} →₀ R),
      (∀ s, e (cls L R s.1) = Finsupp.single s 1) ∧
        ∀ s : K.Simplex q, s.vertices ∈ L → cls L R s = 0 := by
  let f : (K.simplicialChainComplex R).X q →ₗ[R] ({s : K.Simplex q // s.vertices ∉ L} →₀ R) :=
    Finsupp.lsubtypeDomain {s : K.Simplex q | s.vertices ∉ L}
  have hf : LinearMap.ker f = subcomplexChains K L R q := by
    ext c
    rw [LinearMap.mem_ker]
    refine Finsupp.ext_iff.trans ⟨fun h s hs => ?_, fun h s => ?_⟩
    · by_contra hL
      exact (Finsupp.mem_support_iff.1 hs) (h ⟨s, hL⟩)
    · by_contra hs
      exact s.2 (h (Finsupp.mem_support_iff.2 hs))
  have hs : Function.Surjective f := fun c => ⟨c.embDomain (Function.Embedding.subtype _), by
    ext s
    exact Finsupp.embDomain_apply_self _ _ s⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hf.symm).trans (f.quotKerEquivOfSurjective hs),
    fun s => ?_, fun s hs => ?_⟩
  · refine Eq.trans (b := f (Finsupp.single s.1 1)) rfl (Finsupp.ext fun t => ?_)
    classical
    change Finsupp.single s.1 (1 : R) t.1 = _
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · exact (Submodule.Quotient.mk_eq_zero _).2 (Finsupp.single_mem_supported R _ hs)

/-- The differential of a simplex is the alternating sum of its faces. -/
theorem d_cls {q : ℕ} (s : K.Simplex (q + 1)) :
    (relativeChainComplex K L R).d (q + 1) q (cls L R s) =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • cls L R (s.deleteVertex m) := by
  have h1 : (relativeChainComplex K L R).d (q + 1) q (cls L R s) =
      Submodule.Quotient.mk (p := subcomplexChains K L R q)
        (((K.simplicialChainComplex R).d (q + 1) q).hom (Finsupp.single s (1 : R))) :=
    congrArg (fun f => f.hom (cls L R s)) (ChainComplex.of_d
      (fun q => ModuleCat.of R ((K.simplicialChainComplex R).X q ⧸ subcomplexChains K L R q)) _ q)
  have h2 : ((K.simplicialChainComplex R).d (q + 1) q).hom (Finsupp.single s (1 : R)) =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : R) :=
    (congrArg (fun f => f.hom (Finsupp.single s (1 : R))) (ChainComplex.of_d
      (fun q => ModuleCat.of R (K.Simplex q →₀ R)) _ q)).trans
        ((Finsupp.linearCombination_single R _ _).trans (one_smul R _))
  rw [h1, h2]
  exact (map_sum (subcomplexChains K L R q).mkQ _ _).trans
    (Finset.sum_congr rfl fun m _ => map_zsmul (subcomplexChains K L R q).mkQ _ _)

/-- With coefficients in the field with two elements the differential of a `(q + 1)`-simplex is the
sum of its `q`-dimensional faces outside `L`. For a triangulated surface `K`, `L` its boundary and
`q = 1`, a triangle is thus sent to the sum of its interior edges. -/
theorem d_cls_zmod_two {q : ℕ} (s : K.Simplex (q + 1)) :
    (relativeChainComplex K L (ZMod 2)).d (q + 1) q (cls L (ZMod 2) s) =
      ∑ᶠ (e : K.Simplex q) (_ : e.vertices ⊆ s.vertices ∧ e.vertices ∉ L), cls L (ZMod 2) e := by
  classical
  have hinj : Function.Injective fun m : Fin (q + 2) => s.deleteVertex m := fun m m' h =>
    s.vertex.injective <| Finset.erase_injOn _ (s.vertex_mem m) (s.vertex_mem m')
      (congrArg AbstractSimplicialComplex.Simplex.vertices h)
  have hmem (e : K.Simplex q) : e ∈ Finset.univ.image (fun m : Fin (q + 2) => s.deleteVertex m) ↔
      e.vertices ⊆ s.vertices := by
    constructor
    · intro he
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he
      exact Finset.erase_subset _ _
    · intro he
      obtain ⟨v, hv, hve⟩ : ∃ v ∈ s.vertices, v ∉ e.vertices := by
        by_contra! h
        have := Finset.card_le_card (show s.vertices ⊆ e.vertices from h)
        rw [s.card_eq, e.card_eq] at this
        omega
      obtain ⟨m, rfl⟩ : v ∈ Set.range s.vertex := by
        rw [AbstractSimplicialComplex.Simplex.vertex, Finset.range_orderEmbOfFin]
        exact hv
      refine Finset.mem_image.2 ⟨m, Finset.mem_univ _, AbstractSimplicialComplex.Simplex.ext ?_⟩
      refine (Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2
        ⟨fun h => hve (by rwa [← h]), he hx⟩) ?_).symm
      exact ((s.deleteVertex m).card_eq.trans e.card_eq.symm).le
  have hsign (m : ℕ) (x : (relativeChainComplex K L (ZMod 2)).X q) : ((-1) ^ m : ℤ) • x = x := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
    push_cast
    rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul]
  refine ((d_cls K L (ZMod 2) s).trans (Finset.sum_congr rfl fun m _ => hsign m _)).trans ?_
  rw [← Finset.sum_image (f := fun e => cls L (ZMod 2) e) (hinj.injOn),
    finsum_eq_sum_of_support_subset (s := Finset.univ.image fun m => s.deleteVertex m)]
  · refine Finset.sum_congr rfl fun e he => ?_
    by_cases h : e.vertices ∈ L
    · exact ((exists_equiv K L (ZMod 2) q).choose_spec.2 e h).trans
        (finsum_eq_if.trans (if_neg fun h' => h'.2 h)).symm
    · exact (finsum_eq_if.trans (if_pos ⟨(hmem e).1 he, h⟩)).symm
  · intro e he
    by_contra h
    exact he (finsum_eq_if.trans (if_neg fun h' => h ((hmem e).2 h'.1)))

/-- Modulo the boundary of a complex of dimension `n` and with integer coefficients this is the
chain complex that the library uses for relative fundamental classes. -/
theorem relativeChainComplex_boundary (n : ℕ) :
    relativeChainComplex K (K.boundary n) ℤ = K.relativeChainComplex n := rfl

/-- Modulo the empty subcomplex nothing is divided out. -/
theorem subcomplexChains_bot (q : ℕ) : subcomplexChains K ⊥ R q = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun c hc => Finsupp.support_eq_empty.1 ?_
  exact Finset.eq_empty_of_forall_notMem fun s hs => hc hs

/-- Modulo the whole complex there are no relative chains. -/
theorem subsingleton_self (q : ℕ) :
    Subsingleton ((relativeChainComplex K K.toPreAbstractSimplicialComplex R).X q) :=
  Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun _ _ s _ => s.mem)

/-- An edge modulo its two ends: there are no relative `0`-chains, but the edge is a relative
`1`-chain other than zero, although its ends lie in the subcomplex. -/
theorem edge [Nontrivial R] (L : PreAbstractSimplicialComplex (Fin 2))
    (hL : ∀ s, s ∈ L ↔ s = {0} ∨ s = {1}) :
    Subsingleton ((relativeChainComplex ⊤ L R).X 0) ∧
      Nontrivial ((relativeChainComplex ⊤ L R).X 1) := by
  constructor
  · refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun _ _ s _ => ?_)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.card_eq
    change s.vertices ∈ L
    rw [hv, hL]
    exact (by decide : ∀ v : Fin 2, ({v} : Finset (Fin 2)) = {0} ∨ ({v} : Finset (Fin 2)) = {1}) v
  · obtain ⟨e, -⟩ := exists_equiv ⊤ L R 1
    have : Nonempty {s : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 1 // s.vertices ∉ L} :=
      ⟨⟨⟨Finset.univ, Finset.univ_nonempty, rfl⟩, fun h => absurd ((hL _).1 h) (by decide)⟩⟩
    exact e.toEquiv.nontrivial

/-- An edge modulo one of its ends, with coefficients in the field with two elements: the
differential sends the edge to its other end, so the relative homology vanishes. -/
theorem edge_end (L : PreAbstractSimplicialComplex (Fin 2)) (hL : ∀ s, s ∈ L ↔ s = {0}) :
    Function.Bijective ((relativeChainComplex ⊤ L (ZMod 2)).d 1 0) := by
  have hgen (q : ℕ) (s : {s : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex q // s.vertices ∉ L})
      (hs : ∀ t, t = s) : Function.Bijective fun r : ZMod 2 => r • cls L (ZMod 2) s.1 := by
    obtain ⟨f, hf, -⟩ := exists_equiv ⊤ L (ZMod 2) q
    have : Subsingleton {s : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex q // s.vertices ∉ L} :=
      ⟨fun t t' => (hs t).trans (hs t').symm⟩
    refine (f.comp_bijective _).1 ?_
    convert (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) s).symm.bijective using 1
    ext1 r
    refine (map_smul f r _).trans ?_
    rw [hf, Finsupp.smul_single_one]
    rfl
  let v : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 0 :=
    ⟨{1}, Finset.singleton_nonempty _, Finset.card_singleton _⟩
  have hv (t : (⊤ : AbstractSimplicialComplex (Fin 2)).Simplex 0) : t.vertices ∉ L ↔ t = v := by
    rw [AbstractSimplicialComplex.Simplex.ext_iff, hL]
    have ht := t.card_eq
    generalize t.vertices = w at ht
    change ¬w = {0} ↔ w = {1}
    revert w
    decide
  have h0 := hgen 0 ⟨v, (hv v).2 rfl⟩ fun t => Subtype.ext ((hv t).1 t.2)
  have h1 := hgen 1 ⟨⟨Finset.univ, Finset.univ_nonempty, Finset.card_univ⟩, by rw [hL]; decide⟩
    fun t => Subtype.ext (AbstractSimplicialComplex.Simplex.ext
      ((Finset.card_eq_iff_eq_univ _).1 t.1.card_eq))
  refine (Function.Bijective.of_comp_iff _ h1).1 ?_
  convert h0 using 1
  ext1 r
  refine (map_smul ((relativeChainComplex ⊤ L (ZMod 2)).d 1 0).hom r _).trans (congrArg _ ?_)
  refine (d_cls_zmod_two _ L _).trans ?_
  simp only [Finset.subset_univ, true_and, hv]
  exact finsum_mem_singleton

/-- Two triangles with the common edge `e`, modulo the other four edges and with coefficients in
the field with two elements: the differential sends both triangles to `e`, which is not zero. -/
theorem two_triangles (K : AbstractSimplicialComplex (Fin 4))
    (L : PreAbstractSimplicialComplex (Fin 4))
    (hL : ∀ s, s ∈ L ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))), s ⊆ t)
    (t t' : K.Simplex 2) (e : K.Simplex 1) (ht : t.vertices = {0, 1, 2})
    (ht' : t'.vertices = {1, 2, 3}) (he : e.vertices = {1, 2}) :
    (relativeChainComplex K L (ZMod 2)).d 2 1 (cls L (ZMod 2) t) = cls L (ZMod 2) e ∧
      (relativeChainComplex K L (ZMod 2)).d 2 1 (cls L (ZMod 2) t') = cls L (ZMod 2) e ∧
        cls L (ZMod 2) e ≠ 0 := by
  have heL : e.vertices ∉ L := by
    rw [he, hL]
    decide
  have key (u : Finset (Fin 4)) (hu : u = {0, 1, 2} ∨ u = {1, 2, 3}) (x : K.Simplex 1) :
      x.vertices ⊆ u ∧ x.vertices ∉ L ↔ x = e := by
    rw [AbstractSimplicialComplex.Simplex.ext_iff, he, hL]
    have hx := x.card_eq
    generalize x.vertices = w at hx
    rcases hu with rfl | rfl <;> revert w <;> decide
  have hd (u : K.Simplex 2) (hu : u.vertices = {0, 1, 2} ∨ u.vertices = {1, 2, 3}) :
      (relativeChainComplex K L (ZMod 2)).d 2 1 (cls L (ZMod 2) u) = cls L (ZMod 2) e := by
    refine (d_cls_zmod_two K L u).trans ?_
    simp only [key u.vertices hu]
    exact finsum_mem_singleton
  refine ⟨hd t (.inl ht), hd t' (.inr ht'), fun h => ?_⟩
  obtain ⟨f, hf, -⟩ := exists_equiv K L (ZMod 2) 1
  have := hf ⟨e, heL⟩
  rw [h, map_zero] at this
  exact one_ne_zero (Finsupp.single_eq_zero.1 this.symm)

end Published2.SimplicialPairSanity
