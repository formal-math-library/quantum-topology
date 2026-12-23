import Canon.Bordism.Higher.Postcompose
import Canon.Published2.StructuredBordism.BundleMap

/-!
# Changing the tangential structure of bordisms

Bordisms with a tangential structure depend functorially on the structure: a bundle map from `E`
to `E'` turns a bordism with an `(X, E)`-structure into one with an `(X', E')`-structure.  It does
so in families, and compatibly with cutting and with disjoint unions, so that it gives a map of the
`Γ`-objects in `d`-uple simplicial spaces that present the bordism categories.

## Main definitions

* `Published2.StructuredBordism.map hΦ n d`: the map of bordism categories given by a bundle map.
-/

open Bundle CategoryTheory HigherBord

namespace Published2.StructuredBordism

variable {X X' F F' : Type} {E : X → Type} {E' : X' → Type}
  [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace X'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {Φ : TotalSpace F E → TotalSpace F' E'}

omit [NormedSpace ℝ F'] [VectorBundle ℝ F' E'] in
/-- A bundle map, taken constant in a parameter, is a family of fibrewise isomorphisms. -/
private theorem isFibrewiseIso (hΦ : IsBundleMap Φ) (S : Type) [TopologicalSpace S] :
    IsFibrewiseIso fun p : S × TotalSpace F E => Φ p.2 := by
  obtain ⟨hc, h⟩ := hΦ
  choose y e he using h
  have hy : y = fun x => (Φ (zeroSection F E x)).proj := funext fun x =>
    (congrArg TotalSpace.proj (he x 0)).symm
  refine ⟨hc.comp continuous_snd, fun _ => y, fun _ => e, ?_, fun p => he p.2.proj p.2.snd⟩
  rw [hy]
  exact ((FiberBundle.continuous_proj F' E').comp
    (hc.comp (Trivialization.continuous_zeroSection ℝ))).comp continuous_snd

/-- The **change of tangential structure** along a bundle map `Φ` from `E` to `E'`: the map from the
`n`-dimensional bordisms with an `(X, E)`-structure, cut in `d` directions, to those with an
`(X', E')`-structure.  A bordism keeps its manifold and its intervals, and the isomorphism of its
tangent bundle with the pullback of `E` is followed by `Φ`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: gmtw-homotopy-type-cobordism p.20
Convention: the source varies the space X and pulls the bundle back to it; a bundle map amounts to a map of spaces with an isomorphism of the one bundle with the pullback of the other. -/
noncomputable def map (hΦ : IsBundleMap Φ) (n d : ℕ) :
    PBordStrGamma F E n d ⟶ PBordStrGamma F' E' n d where
  app m :=
    { app K :=
        { app L := TypeCat.ofHom (StableStrTuple.postcomp _ (isFibrewiseIso hΦ _))
          naturality _ _ _ := by
            ext p : 3
            exact (p.postcomp_spatial (isFibrewiseIso hΦ _) _).symm }
      naturality _ _ _ := by
        ext L p : 4
        exact (p.postcomp_reindex (isFibrewiseIso hΦ _) _).symm }
  naturality _ _ _ := by
    ext K L p : 6
    exact (p.postcomp_gamma (isFibrewiseIso hΦ _) _).symm

end Published2.StructuredBordism
