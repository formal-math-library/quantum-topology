import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.Threading.Family
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union

/-!
# Threading with a colour for each component

The skein that threads a polynomial along each component commutes with embeddings, is the union
of the two threaded skeins for two pieces moved by embeddings with disjoint ranges, follows a
renumbering of the components exactly, and is carried along families of links. In particular a
link beside a second one threaded by a polynomial only depends on the framed points of the first
link, and the pair may be taken in either order.

## Main results

* `Canon.SkeinModule.threadEach_map`
* `Canon.SkeinModule.threadEach_union_map`
* `Canon.SkeinModule.threadEach_of_band_eq`
* `Canon.SkeinModule.threadEach_map_family`
* `Canon.SkeinModule.threadBeside_eq_of_support_eq`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o₂ : ManifoldOrientation I₂ M₂}
  {R : Type*} [CommRing R] {A : Rˣ} {f : M → N} {g : M₂ → N}

/-- Threading commutes with the map of skein modules induced by an embedding. -/
theorem threadEach_map (K : FramedLink I M) (P : Fin K.numComponents → Polynomial R)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f) :
    threadEach o' A (K.map hf hinj ho.injective_mfderiv) P =
      map R A hf hinj ho (threadEach o A K P) := by
  rw [threadEach_eq_sum (K := K.map hf hinj ho.injective_mfderiv) P
    (L := fun i => (K.parallel i).map hf hinj ho.injective_mfderiv)
    (fun i _ => (K.isParallelCopies_parallel i).map hf hinj ho.injective_mfderiv), threadEach,
    map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((map_smul (map R A hf hinj ho) _ _).trans (congrArg _ (map_mk hf hinj ho _))).symm

/-- Threading two pieces moved by embeddings with disjoint ranges gives the union of the threaded
pieces. -/
theorem threadEach_union_map (K : FramedLink I M) (K' : FramedLink I₂ M₂)
    (P : Fin K.numComponents → Polynomial R) (P' : Fin K'.numComponents → Polynomial R)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f)
    (hg : ContMDiff I₂ J ∞ g) (hginj : Injective g) (hgo : IsOrientationPreserving o₂ o' g)
    (hfg : Disjoint (range f) (range g)) (hd) :
    threadEach o' A
        ((K.map hf hinj ho.injective_mfderiv).union (K'.map hg hginj hgo.injective_mfderiv) hd)
        (Fin.append P P') =
      union₂ R A hf hinj ho hg hginj hgo hfg (threadEach o A K P) (threadEach o₂ A K' P') := by
  obtain ⟨L, hL, h⟩ := exists_parallelCopies_union₂ (A := A) P P' K.isParallelCopies_parallel
    K'.isParallelCopies_parallel hf hinj ho hg hginj hgo hfg hd
  exact (threadEach_eq_sum _ fun i _ => hL i).trans h

/-- A renumbered and reversed family of links carries the threaded skein along with its colours. -/
theorem threadEach_eq_of_family {K K' : FramedLink I M}
    (e : Fin K.numComponents ≃ Fin K'.numComponents) (r : Fin K.numComponents → Bool)
    {Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle I M}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) (h₀ : ∀ i t, Φ i (0, t) = K.band i t)
    (h₁ : ∀ i t, Φ i (1, t) = K'.band (e i) (if r i then -t else t))
    (P : Fin K'.numComponents → Polynomial R) :
    threadEach o A K (P ∘ e) = threadEach o A K' P := by
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (fun i => ?_) fun i _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun hi c => by simpa using hi (e.symm c), fun hi c => by simpa using hi (e c)⟩
  · rw [show e.arrowCongr (Equiv.refl ℕ) i = i ∘ e.symm from rfl]
    congr 1
    · exact (Equiv.prod_comp e fun c => (P c).coeff ((i ∘ e.symm) c)).symm.trans
        (Finset.prod_congr rfl fun c _ => by simp) |>.symm
    · exact mk_eq_mk_of_isIsotopic (FramedLink.IsParallelCopies.isIsotopic_of_family e r hs hb h₀
        h₁ (K.isParallelCopies_parallel i) (K'.isParallelCopies_parallel _))

/-- Threading follows a renumbering of the components and their reversals. -/
theorem threadEach_of_band_eq {K K' : FramedLink I M}
    (e : Fin K.numComponents ≃ Fin K'.numComponents) (r : Fin K.numComponents → Bool)
    (h : ∀ c t, K'.band (e c) (if r c then -t else t) = K.band c t)
    (P : Fin K.numComponents → Polynomial R) :
    threadEach o A K' (P ∘ e.symm) = threadEach o A K P := by
  rw [← threadEach_eq_of_family e r (Φ := fun i p => K.band i p.2)
    (fun i => (K.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
    (fun _ => K.isFramedLinkBand) (fun _ _ => rfl) (fun i t => (h i t).symm) (P ∘ e.symm)]
  simp [Function.comp_assoc]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A link moved by a smooth family of embeddings keeps its threaded skein. -/
theorem threadEach_map_family (K : FramedLink I M) {g : ℝ → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s x, Injective (mfderiv I J (g s) x)) (a b : ℝ)
    {ga gb : M → N} (hga : ga = g a) (hgb : gb = g b)
    (h1 : ContMDiff I J ∞ ga) (h2 : Injective ga) (h3 : ∀ x, Injective (mfderiv I J ga x))
    (h1' : ContMDiff I J ∞ gb) (h2' : Injective gb) (h3' : ∀ x, Injective (mfderiv I J gb x))
    (P : Fin K.numComponents → Polynomial R) :
    threadEach o' A (K.map h1 h2 h3) P = threadEach o' A (K.map h1' h2' h3') P := by
  subst hga hgb
  exact (FramedLink.isSmoothFamily_map K hg hinj himm).threadEach_eq P a b

variable (o A) in
/-- The skein of a link beside a second one along whose components `T` is threaded. -/
def threadBeside (T : Polynomial R) (L K : FramedLink I M) (hd : Disjoint L.image K.image) :
    SkeinModule o R A :=
  threadEach o A (L.union K hd) (Fin.append (fun _ => X) fun _ => T)

/-- The pair may also be taken in the other order. -/
theorem threadBeside_comm (T : Polynomial R) (L K : FramedLink I M)
    (hd : Disjoint K.image L.image) :
    threadEach o A (K.union L hd) (Fin.append (fun _ => T) fun _ => X) =
      threadBeside o A T L K hd.symm := by
  refine (threadEach_of_band_eq (K := K.union L hd) (K' := L.union K hd.symm) finAddFlip
    (fun _ => false) (fun i t => ?_) _).symm.trans (congrArg (threadEach o A _) ?_)
  · show Fin.append L.band K.band (finAddFlip i) t = Fin.append K.band L.band i t
    induction i using Fin.addCases <;> simp [finAddFlip]
  · funext i
    show Fin.append _ _ (finAddFlip.symm i) = Fin.append _ _ i
    induction i using Fin.addCases <;> simp [finAddFlip]

/-- Beside a fixed link only the framed points of the first link matter. -/
theorem threadBeside_eq_of_support_eq (T : Polynomial R) {L L' K : FramedLink I M}
    (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image)
    (h : L.support = L'.support) :
    threadBeside o A T L K hd = threadBeside o A T L' K hd' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem⟩ := FramedLink.exists_family_of_support_eq h
  have hfam := (show FramedLink.IsSmoothFamily Φ from ⟨hΦ, hb⟩).append
    (FramedLink.isSmoothFamily_const K) fun s => hd'.mono_left fun x hx => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      exact mem_image_of_mem _ (hmem i _)
  let e' : Fin (L.numComponents + K.numComponents) ≃ Fin (L'.numComponents + K.numComponents) :=
    finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  refine (congrArg (threadEach o A (L.union K hd)) ?_).trans
    (threadEach_eq_of_family (K' := L'.union K hd') e' (Fin.append r fun _ => false) hfam.1 hfam.2
      (fun i t => ?_) (fun i t => ?_) (Fin.append (fun _ => X) fun _ => T))
  · funext i
    show Fin.append _ _ i = Fin.append _ _ (e' i)
    induction i using Fin.addCases <;> simp [e']
  · show Fin.append Φ _ i (0, t) = Fin.append L.band K.band i t
    induction i using Fin.addCases <;> simp [h0]
  · show Fin.append Φ _ i (1, t) =
      Fin.append L'.band K.band (e' i) (if Fin.append r (fun _ => false) i then -t else t)
    induction i using Fin.addCases <;> simp [e', h1]

/-- Along families of disjoint pairs the skein of the first link beside the threaded second one
does not change. -/
theorem threadBeside_eq_of_family (T : Polynomial R) {n m : ℕ}
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {Ψ : Fin m → ℝ × ℝ → TangentBundle I M}
    (hΦ : FramedLink.IsSmoothFamily Φ) (hΨ : FramedLink.IsSmoothFamily Ψ)
    (hd : ∀ s, Disjoint (hΦ.member s).image (hΨ.member s).image) (a b : ℝ) :
    threadBeside o A T (hΦ.member a) (hΨ.member a) (hd a) =
      threadBeside o A T (hΦ.member b) (hΨ.member b) (hd b) := by
  have e : ∀ s, threadBeside o A T (hΦ.member s) (hΨ.member s) (hd s) =
      threadEach o A ((hΦ.append hΨ hd).member s) (Fin.append (fun _ => X) fun _ => T) := fun s =>
    (threadEach_of_band_eq (K := (hΦ.member s).union (hΨ.member s) (hd s))
      (K' := (hΦ.append hΨ hd).member s) (Equiv.refl _) (fun _ => false)
          (show ∀ (i : Fin (n + m)) t,
        Fin.append Φ Ψ i (s, t) =
          Fin.append (fun j t => Φ j (s, t)) (fun j t => Ψ j (s, t)) i t from fun i t => by
        induction i using Fin.addCases <;> simp) _).symm
  rw [e, e]
  exact (hΦ.append hΨ hd).threadEach_eq _ a b

end Canon.SkeinModule

end
