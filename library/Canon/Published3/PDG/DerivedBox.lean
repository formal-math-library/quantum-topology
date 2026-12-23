import Canon.Lemmas.PDG.TensorHomotopy
import Canon.Published3.PDG.Box
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# The exterior tensor product on homotopy categories and on derived categories

The exterior tensor product of p-DG modules respects homotopies and quasi-isomorphisms in both
modules, so it descends to the homotopy categories and to the derived categories.

## Main definitions

* `Published3.PDG.homotopyBox A B`: the exterior tensor product on the homotopy categories.
* `Published3.PDG.derivedBox A B`: the exterior tensor product on the derived categories.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}

section Homotopy

variable {M M' : PDG.Mod A} {N N' : PDG.Mod B}

omit [Fact p.Prime] [CharP k p] in
/-- The tensor product of maps is additive in the first one. -/
theorem tensorMap_sub_left (f f' : M.carrier →ₗ[k] M'.carrier) (g : N.carrier →ₗ[k] N'.carrier) :
    TensorProduct.map (f - f') g = TensorProduct.map f g - TensorProduct.map f' g :=
  LinearMap.map_sub₂ (TensorProduct.mapBilinear (RingHom.id k) _ _ _ _) f f' g

omit [Fact p.Prime] [CharP k p] in
/-- The tensor product of maps is additive in the second one. -/
theorem tensorMap_sub_right (f : M.carrier →ₗ[k] M'.carrier) (g g' : N.carrier →ₗ[k] N'.carrier) :
    TensorProduct.map f (g - g') = TensorProduct.map f g - TensorProduct.map f g' :=
  map_sub (TensorProduct.mapBilinear (RingHom.id k) _ _ _ _ f) g g'

omit [Fact p.Prime] [CharP k p] in
/-- The homotopy sum of a linear map, read from either end. -/
theorem sum_homotopy_apply {C D : PDG.Alg k p δ} {K : PDG.Mod C} {L : PDG.Mod D}
    (h : K.carrier →ₗ[k] L.carrier) (m : K.carrier) :
    (∑ i ∈ Finset.range p, (L.d ^ (p - 1 - i)).comp (h.comp (K.d ^ i))) m =
      ∑ i ∈ Finset.range p, (L.d ^ i) (h ((K.d ^ (p - 1 - i)) m)) := by
  rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  rfl

/-- The tensor product of a homotopy sum with a map that commutes with the differentials. -/
theorem map_sum_homotopy_left {f h : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    (hf : ∀ m, f m = ∑ i ∈ Finset.range p, (M'.d ^ i) (h ((M.d ^ (p - 1 - i)) m)))
    (hg : ∀ n, g (N.d n) = N'.d (g n)) (t : (M.box N).carrier) :
    TensorProduct.map f g t = ∑ i ∈ Finset.range p, ((M'.box N').d ^ i)
      (TensorProduct.map h g (((M.box N).d ^ (p - 1 - i)) t)) := by
  have h1 : f = ∑ i ∈ Finset.range p, (M'.d ^ (p - 1 - i)).comp (h.comp (M.d ^ i)) :=
    LinearMap.ext fun m => (hf m).trans (sum_homotopy_apply h m).symm
  have h2 := PComplex.map_sum_homotopy M.d M'.d Fact.out (CharP.cast_eq_zero k p) (M.box N).d
    (M'.box N').d ((TensorProduct.mapBilinear (RingHom.id k) M.carrier N.carrier M'.carrier
      N'.carrier).flip g) (fun h => TensorProduct.ext' fun m n => by
        change (M'.d (h m) - h (M.d m)) ⊗ₜ[k] g n = (M'.d (h m) ⊗ₜ[k] g n +
          h m ⊗ₜ[k] N'.d (g n)) - TensorProduct.map h g (M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n)
        rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hg, TensorProduct.sub_tmul,
          add_sub_add_right_eq_sub]) h
  rw [← h1] at h2
  exact (LinearMap.congr_fun h2 t).trans (sum_homotopy_apply (K := M.box N) (L := M'.box N')
    (TensorProduct.map h g) t)

/-- The tensor product of a map that commutes with the differentials with a homotopy sum. -/
theorem map_sum_homotopy_right {f : M.carrier →ₗ[k] M'.carrier} {g h : N.carrier →ₗ[k] N'.carrier}
    (hf : ∀ m, f (M.d m) = M'.d (f m))
    (hg : ∀ n, g n = ∑ i ∈ Finset.range p, (N'.d ^ i) (h ((N.d ^ (p - 1 - i)) n)))
    (t : (M.box N).carrier) :
    TensorProduct.map f g t = ∑ i ∈ Finset.range p, ((M'.box N').d ^ i)
      (TensorProduct.map f h (((M.box N).d ^ (p - 1 - i)) t)) := by
  have h1 : g = ∑ i ∈ Finset.range p, (N'.d ^ (p - 1 - i)).comp (h.comp (N.d ^ i)) :=
    LinearMap.ext fun n => (hg n).trans (sum_homotopy_apply h n).symm
  have h2 := PComplex.map_sum_homotopy N.d N'.d Fact.out (CharP.cast_eq_zero k p) (M.box N).d
    (M'.box N').d (TensorProduct.mapBilinear (RingHom.id k) M.carrier N.carrier M'.carrier
      N'.carrier f) (fun h => TensorProduct.ext' fun m n => by
        change f m ⊗ₜ[k] (N'.d (h n) - h (N.d n)) = (M'.d (f m) ⊗ₜ[k] h n +
          f m ⊗ₜ[k] N'.d (h n)) - TensorProduct.map f h (M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n)
        rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hf, TensorProduct.tmul_sub,
          add_sub_add_left_eq_sub]) h
  rw [← h1] at h2
  exact (LinearMap.congr_fun h2 t).trans (sum_homotopy_apply (K := M.box N) (L := M'.box N')
    (TensorProduct.map f h) t)

/-- Homotopic morphisms in the first variable have homotopic exterior tensor products. -/
theorem homotopic_boxMap_left {f f' : M ⟶ M'} (hf : PDG.homotopic A f f') (g : N ⟶ N') :
    PDG.homotopic (PDG.Alg.tensor A B) (boxMap f g) (boxMap f' g) := by
  obtain ⟨h, hdeg, hh⟩ := hf
  refine ⟨boxLinearMap h g.toLinearMap, fun i t ht => ?_, fun t => ?_⟩
  · have := tensorMap_mem (f := h.restrictScalars k) (g := g.toLinearMap.restrictScalars k)
      (a := -(((p : ℤ) - 1) * δ)) (b := 0) hdeg
      (fun i n hn => (add_zero i).symm ▸ g.map_mem i n hn) ht
    rwa [add_zero, ← sub_eq_add_neg] at this
  · have := map_sum_homotopy_left (f := f.toLinearMap.restrictScalars k -
      f'.toLinearMap.restrictScalars k) (h := h.restrictScalars k)
      (g := g.toLinearMap.restrictScalars k) hh g.map_d t
    rwa [tensorMap_sub_left] at this

/-- Homotopic morphisms in the second variable have homotopic exterior tensor products. -/
theorem homotopic_boxMap_right (f : M ⟶ M') {g g' : N ⟶ N'} (hg : PDG.homotopic B g g') :
    PDG.homotopic (PDG.Alg.tensor A B) (boxMap f g) (boxMap f g') := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨boxLinearMap f.toLinearMap h, fun i t ht => ?_, fun t => ?_⟩
  · have := tensorMap_mem (f := f.toLinearMap.restrictScalars k) (g := h.restrictScalars k)
      (a := 0) (b := -(((p : ℤ) - 1) * δ))
      (fun i m hm => (add_zero i).symm ▸ f.map_mem i m hm) hdeg ht
    rwa [zero_add, ← sub_eq_add_neg] at this
  · have := map_sum_homotopy_right (f := f.toLinearMap.restrictScalars k)
      (g := g.toLinearMap.restrictScalars k - g'.toLinearMap.restrictScalars k)
      (h := h.restrictScalars k) f.map_d hh t
    rwa [tensorMap_sub_right] at this

end Homotopy

variable (A B) in
/-- The exterior tensor product on the homotopy categories, a functor of both modules: the image of
`M ⊠ N` depends only on the images of `M` and `N`, and the class of `f ⊠ g` only on the classes of
`f` and `g`.

See more: khovanov-qi-approach-categorification-some p.52
Convention: the source has the nilHecke algebras for `A` and `B`, and `⊠` on modules and on Grothendieck groups; this is the functor on homotopy categories behind it. -/
def homotopyBox : PDG.HomotopyCategory A ⥤ PDG.HomotopyCategory B ⥤
    PDG.HomotopyCategory (PDG.Alg.tensor A B) :=
  CategoryTheory.Quotient.lift _
    { obj := fun M => CategoryTheory.Quotient.lift _ ((box A B).obj M ⋙ Quotient.functor _)
        fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_boxMap_right (𝟙 M) h)
      map := fun f => Quotient.natTransLift _
        (Functor.whiskerRight ((box A B).map f) (Quotient.functor _))
      map_id := fun M => NatTrans.ext <| funext fun N =>
        (congrArg (Quotient.functor _).map (boxMap_id M N.as)).trans
          (CategoryTheory.Functor.map_id _ _)
      map_comp := fun f f' => NatTrans.ext <| funext fun N =>
        (congrArg (Quotient.functor _).map (boxMap_comp f f' (𝟙 N.as) (𝟙 N.as))).trans
          (CategoryTheory.Functor.map_comp _ _ _) }
    fun _ _ _ _ h => NatTrans.ext <| funext fun N =>
      CategoryTheory.Quotient.sound _ (homotopic_boxMap_left h (𝟙 N.as))

section QuasiIso

variable {M M' : PDG.Mod A} {N N' : PDG.Mod B}

/-- The tensor product of a null-homotopic map of p-complexes with a map of p-complexes is
null-homotopic. -/
theorem isNullHomotopic_map_left {f : M.carrier →ₗ[k] M'.carrier}
    (hf : PDG.IsNullHomotopic k (M := M) (N := M') f) (N : PDG.Mod B) :
    PDG.IsNullHomotopic k (M := M.box N) (N := M'.box N) (TensorProduct.map f LinearMap.id) := by
  obtain ⟨h, hdeg, hh⟩ := hf
  refine ⟨TensorProduct.map h LinearMap.id, fun i t ht => ?_,
    map_sum_homotopy_left hh fun _ => rfl⟩
  have := tensorMap_mem (f := h) (g := LinearMap.id) (N' := N) (a := -(((p : ℤ) - 1) * δ)) (b := 0)
    hdeg (fun i n hn => (add_zero i).symm ▸ hn) ht
  rwa [add_zero, ← sub_eq_add_neg] at this

/-- The tensor product of a map of p-complexes with a null-homotopic map of p-complexes is
null-homotopic. -/
theorem isNullHomotopic_map_right (M : PDG.Mod A) {g : N.carrier →ₗ[k] N'.carrier}
    (hg : PDG.IsNullHomotopic k (M := N) (N := N') g) :
    PDG.IsNullHomotopic k (M := M.box N) (N := M.box N') (TensorProduct.map LinearMap.id g) := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨TensorProduct.map LinearMap.id h, fun i t ht => ?_,
    map_sum_homotopy_right (fun _ => rfl) hh⟩
  have := tensorMap_mem (f := LinearMap.id) (g := h) (M' := M) (a := 0) (b := -(((p : ℤ) - 1) * δ))
    (fun i n hn => (add_zero i).symm ▸ hn) hdeg ht
  rwa [zero_add, ← sub_eq_add_neg] at this

/-- The exterior tensor product of a quasi-isomorphism with an identity is a quasi-isomorphism. -/
theorem isQuasiIso_boxMap_left {f : M ⟶ M'} (hf : PDG.IsQuasiIso f) (N : PDG.Mod B) :
    PDG.IsQuasiIso (boxMap f (𝟙 N)) := by
  obtain ⟨g, hg, hgd, h, h'⟩ := hf
  refine ⟨TensorProduct.map g LinearMap.id, fun i t ht => ?_, tensorMap_d hgd fun _ => rfl, ?_, ?_⟩
  · have := tensorMap_mem (f := g) (g := LinearMap.id) (N' := N) (a := 0) (b := 0)
      (fun i n hn => (add_zero i).symm ▸ hg i n hn) (fun i n hn => (add_zero i).symm ▸ hn) ht
    rwa [add_zero, add_zero] at this
  · have := isNullHomotopic_map_left (f := g ∘ₗ f.toLinearMap.restrictScalars k - LinearMap.id) h N
    rw [tensorMap_sub_left, TensorProduct.map_id] at this
    have e := TensorProduct.map_comp g (LinearMap.id (M := N.carrier))
      (f.toLinearMap.restrictScalars k) LinearMap.id
    rw [LinearMap.comp_id] at e
    rwa [e] at this
  · have := isNullHomotopic_map_left (f := f.toLinearMap.restrictScalars k ∘ₗ g - LinearMap.id) h' N
    rw [tensorMap_sub_left, TensorProduct.map_id] at this
    have e := TensorProduct.map_comp (f.toLinearMap.restrictScalars k)
      (LinearMap.id (M := N.carrier)) g LinearMap.id
    rw [LinearMap.comp_id] at e
    rwa [e] at this

/-- The exterior tensor product of an identity with a quasi-isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_boxMap_right (M : PDG.Mod A) {f : N ⟶ N'} (hf : PDG.IsQuasiIso f) :
    PDG.IsQuasiIso (boxMap (𝟙 M) f) := by
  obtain ⟨g, hg, hgd, h, h'⟩ := hf
  refine ⟨TensorProduct.map LinearMap.id g, fun i t ht => ?_, tensorMap_d (fun _ => rfl) hgd, ?_,
    ?_⟩
  · have := tensorMap_mem (f := LinearMap.id) (g := g) (M' := M) (a := 0) (b := 0)
      (fun i n hn => (add_zero i).symm ▸ hn) (fun i n hn => (add_zero i).symm ▸ hg i n hn) ht
    rwa [add_zero, add_zero] at this
  · have := isNullHomotopic_map_right M
      (g := g ∘ₗ f.toLinearMap.restrictScalars k - LinearMap.id) h
    rw [tensorMap_sub_right, TensorProduct.map_id] at this
    have e := TensorProduct.map_comp (LinearMap.id (M := M.carrier)) g LinearMap.id
      (f.toLinearMap.restrictScalars k)
    rw [LinearMap.comp_id] at e
    rwa [e] at this
  · have := isNullHomotopic_map_right M
      (g := f.toLinearMap.restrictScalars k ∘ₗ g - LinearMap.id) h'
    rw [tensorMap_sub_right, TensorProduct.map_id] at this
    have e := TensorProduct.map_comp (LinearMap.id (M := M.carrier))
      (f.toLinearMap.restrictScalars k) LinearMap.id g
    rw [LinearMap.comp_id] at e
    rwa [e] at this

end QuasiIso

omit [Fact p.Prime] [CharP k p] in
/-- The identities are quasi-isomorphisms. -/
instance containsIdentities_quasiIso : (PDG.quasiIso A).ContainsIdentities where
  id_mem X := ⟨𝟙 X.as, ⟨LinearMap.id, fun _ _ h => h, fun _ => rfl,
    ⟨0, fun _ _ _ => zero_mem _, fun m => (sub_self m).trans (by simp)⟩,
    ⟨0, fun _ _ _ => zero_mem _, fun m => (sub_self m).trans (by simp)⟩⟩,
    CategoryTheory.Functor.map_id _ _⟩

/-- The exterior tensor product sends quasi-isomorphisms to isomorphisms of the derived category. -/
theorem isInvertedBy_homotopyBox :
    (PDG.quasiIso A).IsInvertedBy₂ (PDG.quasiIso B) (homotopyBox A B ⋙
      (Functor.whiskeringRight _ _ _).obj (PDG.quasiIso (PDG.Alg.tensor A B)).Q) := by
  rintro ⟨M, N⟩ ⟨M', N'⟩ ⟨φ, ψ⟩ ⟨⟨f, hf, hφ⟩, ⟨g, hg, hψ⟩⟩
  obtain rfl : _ = φ := hφ
  obtain rfl : _ = ψ := hψ
  have h1 := (PDG.quasiIso (PDG.Alg.tensor A B)).Q_inverts _
    ⟨boxMap f (𝟙 N.as), isQuasiIso_boxMap_left hf N.as, rfl⟩
  have h2 := (PDG.quasiIso (PDG.Alg.tensor A B)).Q_inverts _
    ⟨boxMap (𝟙 M'.as) g, isQuasiIso_boxMap_right M'.as hg, rfl⟩
  exact IsIso.comp_isIso' h1 h2

variable (A B) in
/-- The exterior tensor product on the derived categories, a functor of both modules: it sends the
images of `M` and `N` to the image of `M ⊠ N`. It is determined by this up to isomorphism. No
resolutions are needed, since `⊠` respects quasi-isomorphisms in both modules.

See more: khovanov-qi-approach-categorification-some p.52
Convention: the source has the nilHecke algebras for `A` and `B` and speaks of the map that `⊠` induces on Grothendieck groups; this is the functor on derived categories behind it. -/
def derivedBox : PDG.DerivedCategory A ⥤ PDG.DerivedCategory B ⥤
    PDG.DerivedCategory (PDG.Alg.tensor A B) :=
  (Localization.lift₂ _ isInvertedBy_homotopyBox (PDG.quasiIso A).Q (PDG.quasiIso B).Q :
    (PDG.quasiIso A).Localization ⥤ (PDG.quasiIso B).Localization ⥤
      (PDG.quasiIso (PDG.Alg.tensor A B)).Localization)

end Published3.PDG
