import Canon.RingTheory.AdicCompletion.Map
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Sanity

noncomputable section

open scoped TensorProduct

universe u

namespace AdicCompletionMapWitnesses

open AlgebraicGeometry AlgebraicGeometry.MeromorphicJets

/-- `rt-con-action-j-mer-m`, characterisation 1: for `B` of finite type and infinitesimally close
`x, y`, a power of the graph ideal of `x` lies in that of `y` (so the identity of `B ⊗ R` induces
`FormalDisc.conn`), and `FormalDisc.conn` carries the pole submonoid of `x` into that of `y` (so
it induces `PuncturedDisc.conn`, and `MeromorphicJetGroup.conn` on points).
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem graphIdeal_pow_le_and_pole_le_comap_conn {k B R : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [CommRing R] [Algebra k R] [Algebra.FiniteType k B] (x y : B →ₐ[k] R)
    (h : InfinitesimallyClose x y) :
    (∃ p : ℕ, graphIdeal x ^ p ≤ graphIdeal y) ∧
      poleSubmonoid x ≤ (poleSubmonoid y).comap (FormalDisc.conn x y h) :=
  ⟨LoopGroupSanity.exists_graphIdeal_pow_le h, fun _ ha =>
    AdicCompletion.exists_pow_le_span_mapAlgHom _ _ (fun n =>
      let ⟨p, hp⟩ := Algebra.TensorProduct.exists_ker_productMap_id_pow_le (x := y) (y := x)
        fun b => by rw [← neg_sub]; exact (h b).neg
      ⟨p * n, fun _ hb => Ideal.mem_map_of_mem (AlgHom.id B (B ⊗[k] R))
        (by rw [pow_mul] at hb; exact Ideal.pow_right_mono hp n hb)⟩) ha⟩

/-- `rt-con-action-j-mer-m`, characterisation 2: the canonical connection on `J^mer(𝒢)`
satisfies the connection laws. The connection from `x` to itself is trivial, and the statement
also records its behaviour with respect to the connection from `y` to `x`. The connection of any
horizontal action on `M` satisfies the same laws.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem meromorphicJetGroup_conn_laws {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (h : InfinitesimallyClose x x)
        (g : MeromorphicJetGroup k B 𝒢 x), MeromorphicJetGroup.conn 𝒢 x x h g = g) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] (x y z : B →ₐ[k] R)
        (hxy : InfinitesimallyClose x y) (hyz : InfinitesimallyClose y z)
        (hxz : InfinitesimallyClose x z) (g : MeromorphicJetGroup k B 𝒢 x),
        MeromorphicJetGroup.conn 𝒢 y z hyz (MeromorphicJetGroup.conn 𝒢 x y hxy g) =
          MeromorphicJetGroup.conn 𝒢 x z hxz g) ∧
      (∀ (R R' : Type u) [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
        (φ : R →ₐ[k] R') (x y : B →ₐ[k] R) (h : InfinitesimallyClose x y)
        (g : MeromorphicJetGroup k B 𝒢 x),
        MeromorphicJetGroup.map 𝒢 φ y (MeromorphicJetGroup.conn 𝒢 x y h g) =
          MeromorphicJetGroup.conn 𝒢 (φ.comp x) (φ.comp y) (h.map φ)
            (MeromorphicJetGroup.map 𝒢 φ x g)) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] (x y : B →ₐ[k] R)
        (h : InfinitesimallyClose x y) (h' : InfinitesimallyClose y x)
        (g : MeromorphicJetGroup k B 𝒢 x),
        MeromorphicJetGroup.conn 𝒢 y x h' (MeromorphicJetGroup.conn 𝒢 x y h g) = g) ∧
      (∀ (A : HorizontalMeromorphicJetAction k B 𝒢) (R : Type u) [CommRing R] [Algebra k R]
        (x : B →ₐ[k] R) (h : InfinitesimallyClose x x), A.conn R x x h = Equiv.refl _) ∧
      (∀ (A : HorizontalMeromorphicJetAction k B 𝒢) (R : Type u) [CommRing R] [Algebra k R]
        (x y z : B →ₐ[k] R) (hxy : InfinitesimallyClose x y) (hyz : InfinitesimallyClose y z)
        (hxz : InfinitesimallyClose x z),
        (A.conn R x y hxy).trans (A.conn R y z hyz) = A.conn R x z hxz) ∧
      (∀ (A : HorizontalMeromorphicJetAction k B 𝒢) (R R' : Type u) [CommRing R] [Algebra k R]
        [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (x y : B →ₐ[k] R)
        (h : InfinitesimallyClose x y) (m : A.M R x),
        A.map φ y (A.conn R x y h m) =
          A.conn R' (φ.comp x) (φ.comp y) (h.map φ) (A.map φ x m)) :=
  ⟨fun _ _ _ x h g => LoopGroupSanity.meromorphicJetGroup_conn_self 𝒢 x h g,
    fun _ _ _ x y z hxy hyz hxz g =>
      LoopGroupSanity.meromorphicJetGroup_conn_trans 𝒢 x y z hxy hyz hxz g,
    fun _ _ _ _ _ _ φ x y h g => LoopGroupSanity.meromorphicJetGroup_map_conn 𝒢 φ x y h g,
    fun _ _ _ x y h h' g => LoopGroupSanity.meromorphicJetGroup_conn_conn 𝒢 x y h h' g,
    fun A R _ _ x h => A.conn_refl R x h,
    fun A R _ _ x y z hxy hyz hxz => A.conn_trans R x y z hxy hyz hxz,
    fun A _ _ _ _ _ _ φ x y h m => A.conn_map φ x y h m⟩

/-- `rt-con-action-j-mer-m`, characterisation 3: the regular action of `J^mer(𝒢)` on itself
gives a `HorizontalMeromorphicJetAction` (`LoopGroupSanity.regularHorizontalAction`), and this
action is faithful.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem regularHorizontalAction_act_faithful {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] :
    ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (g : MeromorphicJetGroup k B 𝒢 x),
      (∀ m, (LoopGroupSanity.regularHorizontalAction (k := k) (B := B) 𝒢).act R x g m = m) →
        g = 1 :=
  fun _ _ _ x g h => (mul_one g).symm.trans (h (1 : MeromorphicJetGroup k B 𝒢 x))

/-- `rt-con-action-j-mer-m`, characterisation 5: over a reduced test ring infinitesimally close
points coincide, and the canonical connection on `J^mer(𝒢)` is then the identity.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem conn_eq_cast_of_isReduced {k B R : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k B] (𝒢 : Type u) [CommRing 𝒢]
    [HopfAlgebra B 𝒢] [IsReduced R] (x y : B →ₐ[k] R) (h : InfinitesimallyClose x y) :
    ∃ e : x = y, ∀ g : MeromorphicJetGroup k B 𝒢 x,
      MeromorphicJetGroup.conn 𝒢 x y h g = e ▸ g := by
  obtain rfl := LoopGroupSanity.eq_of_infinitesimallyClose h
  exact ⟨rfl, fun g => LoopGroupSanity.meromorphicJetGroup_conn_self 𝒢 x h g⟩

/-- `rt-con-ind-scheme-j-mer-meromorphic-jets-action-m`, characterisation 2: when the graph ideal
of `x` is principal, generated by `f`, the image of `f` lies in the pole submonoid, and the
punctured disc is the formal disc localized away from it.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem puncturedDisc_away_of_graphIdeal_eq_span {k B R : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (f : B ⊗[k] R)
    (hf : graphIdeal x = Ideal.span {f}) :
    algebraMap (B ⊗[k] R) (FormalDisc x) f ∈ poleSubmonoid x ∧
      IsLocalization.Away (algebraMap (B ⊗[k] R) (FormalDisc x) f) (PuncturedDisc x) :=
  ⟨LoopGroupSanity.generator_mem_poleSubmonoid x f hf,
    LoopGroupSanity.PuncturedDisc.isLocalization_away x _
      ((congrArg (Ideal.map (algebraMap (B ⊗[k] R) (FormalDisc x))) hf).trans
        (by rw [Ideal.map_span, Set.image_singleton]))⟩

/-- `rt-con-ind-scheme-j-mer-meromorphic-jets-action-m`, characterisation 3: `J^mer` is functorial
in `(R, x)`: base change carries the graph ideal of `x` onto that of `φ ∘ x`, and the base change
maps of punctured discs and of `J^mer(𝒢)` satisfy the identity and composition laws.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem meromorphicJetGroup_functorial {k B R R' R'' : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] (φ : R →ₐ[k] R')
    (ψ : R' →ₐ[k] R'') (x : B →ₐ[k] R) :
    (graphIdeal x).map (tensorMap (B := B) φ) = graphIdeal (φ.comp x) ∧
      (∀ w : PuncturedDisc x, PuncturedDisc.map (AlgHom.id k R) x w = w) ∧
      (∀ w : PuncturedDisc x,
        PuncturedDisc.map ψ (φ.comp x) (PuncturedDisc.map φ x w) =
          PuncturedDisc.map (ψ.comp φ) x w) ∧
      (∀ g : MeromorphicJetGroup k B 𝒢 x, MeromorphicJetGroup.map 𝒢 (AlgHom.id k R) x g = g) ∧
      (∀ g : MeromorphicJetGroup k B 𝒢 x,
        MeromorphicJetGroup.map 𝒢 ψ (φ.comp x) (MeromorphicJetGroup.map 𝒢 φ x g) =
          MeromorphicJetGroup.map 𝒢 (ψ.comp φ) x g) :=
  ⟨LoopGroupSanity.graphIdeal_map φ x, LoopGroupSanity.puncturedDisc_map_id x,
    LoopGroupSanity.puncturedDisc_map_comp φ ψ x, LoopGroupSanity.meromorphicJetGroup_map_id 𝒢 x,
    LoopGroupSanity.meromorphicJetGroup_map_comp 𝒢 φ ψ x⟩

/-- `rt-con-ind-scheme-j-mer-meromorphic-jets-action-m`, characterisation 4: the regular action of
`J^mer(𝒢)` on itself is a `MeromorphicJetAction` (`LoopGroupSanity.regularAction`: a functor on
test points with a pointwise action natural for base change), and it is faithful.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem regularAction_act_faithful {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] :
    ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (g : MeromorphicJetGroup k B 𝒢 x),
      (∀ m, (LoopGroupSanity.regularAction (k := k) (B := B) 𝒢).act R x g m = m) → g = 1 :=
  fun _ _ _ x g h => (mul_one g).symm.trans (h (1 : MeromorphicJetGroup k B 𝒢 x))

end AdicCompletionMapWitnesses
