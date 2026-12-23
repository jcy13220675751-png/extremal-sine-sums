module

public import SinSum.FourScreenBase

@[expose] public section

namespace SinSum.FourScreen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- The same certified 1024-entry table in a base-2^21 integer. -/
def bits : ℕ := 0x795243c4941df4b2ee26276536bac9e1d350ae829473552394addc7598e22e37057eb7cc69bb676dc35e6d5c3364ec5af7c2d64156a626b4d22da399ad0515676b13356d597c1cca66e64769b1dd018bf66c482d61857b064e180392bea625e9822eeeb5748c0b8d1b5baf02d7ab968f0ab306758ca92c09215d690ad45355eb4aa9a2951f6ca78ee53118a92e05469baa1e46503dda7c4f53b5989c4684d709a65f293032096b644aaa324fcdd2526e9134647eb2239e491a39e8bc1c4533d22439d0f6ca865f44284a20ed1504c0e810db3fde01f9ae0fa3827bcdd3d4061e4d34efd4276a093aac21d0448e59687186a3821a1bc04cdb80c6c80d35a151a8170d1946678ff332b91947e8c7d3062b4c30c0b9813e0be3e25df002e61316e590b4d72594262c0d595bd20ab9fa54acb29c58949ac0a2990502f9278a1937e9c99c484bcbb255b61268dc9123a4781d2339b9159b488b7a43528212579051448081e3f3e81f1ef0f4fbc7883a3b4671d2668e554070be0376ad1b3c38d61f86932633ac51960a8c760c61e1c300b8179400b91985acd62c88f15d688ab4c853f64292521428889dfbc4d5da25e0a128a38912904704422bbf10fbe884d6c40eb21fb790f7dc8790643b1361cd3e0e10106dba0357de1a1170cb30862f34302b61770a0b66e058b402b1ca14f1e0a2bc04efd82652a129580901e845d1421ce2105bf07e9803d3101d8f80e45706e2b0351e01997c0c52705eda02d99415e740a833050a8026a44127ec08d7f043968203fc0f5ea07510037a801a6d00c87805ee902cdd8152c809f9c04b0e0233a0107f807b5a0398201abd80c66805bbc02a470136a808e24040c401d6000d42005f3402a76012cf0084400399c018d600a9500472001d6400be8004b4001cd000a94003ac0012d0005480012c00024000000000900012c001520012d000eb000a9400734004b4002fa001d64011c800a950063580399c02110012cf00a9d805f340350801d6001031008e2404daa02a47016ef00c66806af60398201ed68107f808ce804b0e027e70152c80b37605ee90321e01a6d00dea00751003d7a8203fc10e5a08d7f049fb026a44142a00a8330579d02d99417b680c5270665f0351e01b8ac0e4570763e03d3101fa60105bf08738845d142407a129580994a84efd828af014f1e0ac72858b402d9b81770a0c0ad862f3432cc21a1170d5f786dba0384041cd3e0ec4d8790643df721fb79103ac884d6c43efa22bbf11c110912904a28e25e0a1357689dfbc50a222925214fd90ab4c8575a22c88f16b358b91985e500300b8187870c760c6582a33ac51a4c98d61f86cf0e376ad1c2f80e55407499a3b4671e20e8f4fbc7c7bc3f3e8202079051448495e43528222de9159b48ce6e4781d2448e9268dc956d84bcbb26712137e9c9e286502f928a64149ac0a716254acb2ae7e95bd20b0356594262d35c96e590b984c5df002f8f89813e0c302e62b4c31f4c1947e8ccae4678ff346519a8170d68546c80d36e031bc04ce08687186a3965a1d0448eab0876a093bf509e4d34f50187bcdd3e8e09f9ae0ff780810db41303a0ed150a128865f443db2a2439d14cf48bc1c468e7a39e491fac8913464949ba4fcdd2aa8c96b644c0c8265f2935c269c4684ed6627c4f540f76a1e4651a6ea92e054c462a78ee547db2a9a2957ad2ad453575a42c0921632a4b30675a3c2ad7ab96ebc0b8d1b5d2302eeeb57a608bea62600e4b064e18615ec482d62fd9b1dd0191da6ca66e65f073356d59dac4d051568e66b4d22da989ad64156bdf0b64ec5b570cdc35e6ed9db7cc69c15fae22e371d66394addcd548e829474d42bac9e1d94daee26277d2cbc4941e5490f42407ad1bbdc8bdf144cfa21d7dd093f481dfd3f5001eb80cedc0c722093670619c83cc1424596152890c12186c7cc3c33a2113d1206a89c19453fd22cf6517f6a8cb8ec6bb2a38ce31de118fad64834fe4499923c52929e849ad1e5056d29a1d958bdcb234a5c03f2f7649874fcc9746679f5354189b596ce08de7326f3b02c9e38b4f77d67e99340b91a112750e3fa89f4546639a3e62524d0a953674c017a6b3653b2d6a05df5191ba979cd51522ab69157139ac38dd673b6b65615c863aef02d7ce62c123561e8bb19f5d924eacbcf1673a4b445fda771ed657d6c7a2b6e39dbc4cae0bbd71a76b977ddd0db6eaf9776c15bc025de51b2f50f37bc72be82adf908efefb980b80c0f86e0ca1708bcf85933c363461fe1f1251d8a57fc5c2ce32c6f1bb8d8f059c816a6454df24f05939b4ca5e765773f2df6f98186cc99e66936336cb79c7c4cec89e7a9233f6c5a0c62d0ea468b84b47d85a4f57d2fe869c0bb500e1a9097d5050eac243580c5ad018d6fd96bbcbf5fd1fb0dd2d8e7c6cb007675d9b49badac356d9bf36eae3b83c7dc8ffee806775c29bbbf0de4d76f5d377c99bbf22ddffb770324383325c2675e199c70ff6f898bbc58c0e328171c4938fa4dc8906e4a6372819b957c9cb741e613ef3365f9b121ce368e770f73e2cba0649d0d75e8bd1f486bfa5735d3561e9f83f52227aa3d5d5b27eb22175b4ebaec1dd7ec0ec3a7f63eefb3007da028ed414f6c01fb6f83dbf58ee365f7386bbaa8bddc4cef197f7a7bbbe113df700efea9780e03c1315e0f6ff0a97f86b2fc4087e2596f156278bf37c6963e3971f1f05f90a07c8da5e4afdf2782794b97cad43e5a38f2ed57983dbcc83be671ff34fdf9b2cbcde89e71b0f39fbf9d863cf029e79eaf3dcdf9f49bcfd17e7fcbf4072fa076bd0553e8352f41eb7a10d3d08dbe8480f4236fa10d3d07ade8352f4154fa076bd01cbe7fcbf3f45f9f49bcf737e79eaf3c0a79d863ce7efe71b0f37a279b2cbcd3f7e671ff320ef983dbcbb55e5a38f2b50f94b97c9e09e4afdf2369790a07c7c17e3971f1a58f8bf37c5589e2596f1021f86b2fc2a5fe0f6ff04c5780e03bfaa5df700ef844f7a7bbbc65fddc4ceeaa2f7386bb8d97dbf58edbe0f6c01fb5053da028ecc01f63eefb0e9fd7ec0ebb0775b4ebac885d5b27ea8f5752227a7e0fd3561e95cd7486bfa2f47d0d75e819273e2cb9dc3dce368e6c4873365f984fbcb741e55f272819b9298dc8906e3e9371c4938ca05c58c0e262ef0ff6f86671c2675e0cc97032437feddbf22ddf266ef5d377935dbbbf0dd70a6e8067723ffb83c7dbab8ed9bf36b0d5b49bad9d766cb007639f1b0dd2d7f47ebbcbf5bf65ad018d60316ac24354143a9097d403869c0bb4bfa1a4f57d1f6168b84b43a91a0c62cfdb167a9233b2279c7c4cdb2de693633267998186cb7dbe5773f2979d939b4c93c16454df205a98f059c6ee3632c6f170b38a57fc494761fe1f0d8d185933c22f3e0ca1703e1b80b80bfbee5f908efa0ab7bc72bd43cde51b2f009776c15babe5dd0db6e5df771a76b82ef5bc4cadb8e76c7a2b595f5a771ed117f673a4b2f3c5924eac67d761e8bb048d57ce62bbc0b5c863ad9585673b6b0e3757139aada4551522a5e735191ba8177d3b2d69acd94c017a54d9d24d0a8f98946639a27d150e3fa8449d40b919fa64cf77d678e2d3b02c9cc9bce08de6d65b3541899e7d4c974661d3f2f7649700fcb234a562f729a1d9415b49ad1e4a7a123c52912664834fe3eb591de118e338c6bb2a32e3b17f6a8b3d9453fd2270651206a8844f43c33a1b1f30c121854a24245960f3050619c824d9c0c722033b7001eb7f4fd3f481df7424fa21d7c5133dc8bdeb46ef4240
def lookup (n : ℕ) : ℤ := ((bits >>> (21*n)) % 2097152 : ℕ) - (1000001:ℤ)
def quickLower (j : ℤ) := lookup (j%1024).toNat

def check (j : ℕ) : Bool := decide (lookup j = Dyadic.data[j]!)
private theorem chunk0 : ((List.range 64).all fun k => check (0+k)) = true := by decide +kernel
private theorem chunk1 : ((List.range 64).all fun k => check (64+k)) = true := by decide +kernel
private theorem chunk2 : ((List.range 64).all fun k => check (128+k)) = true := by decide +kernel
private theorem chunk3 : ((List.range 64).all fun k => check (192+k)) = true := by decide +kernel
private theorem chunk4 : ((List.range 64).all fun k => check (256+k)) = true := by decide +kernel
private theorem chunk5 : ((List.range 64).all fun k => check (320+k)) = true := by decide +kernel
private theorem chunk6 : ((List.range 64).all fun k => check (384+k)) = true := by decide +kernel
private theorem chunk7 : ((List.range 64).all fun k => check (448+k)) = true := by decide +kernel
private theorem chunk8 : ((List.range 64).all fun k => check (512+k)) = true := by decide +kernel
private theorem chunk9 : ((List.range 64).all fun k => check (576+k)) = true := by decide +kernel
private theorem chunk10 : ((List.range 64).all fun k => check (640+k)) = true := by decide +kernel
private theorem chunk11 : ((List.range 64).all fun k => check (704+k)) = true := by decide +kernel
private theorem chunk12 : ((List.range 64).all fun k => check (768+k)) = true := by decide +kernel
private theorem chunk13 : ((List.range 64).all fun k => check (832+k)) = true := by decide +kernel
private theorem chunk14 : ((List.range 64).all fun k => check (896+k)) = true := by decide +kernel
private theorem chunk15 : ((List.range 64).all fun k => check (960+k)) = true := by decide +kernel

theorem quickLower_eq (a : ℤ) : quickLower a = Dyadic.lower a := by
  let j := (a%1024).toNat
  have hj : j < 1024 := by dsimp [j]; omega
  let k := j%64
  have hk : k ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hd : j/64 < 16 := by omega
  have v : check j = true := by
    interval_cases h : j/64 <;> first
    | exact (show j = 0+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk0 k hk)
    | exact (show j = 64+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk1 k hk)
    | exact (show j = 128+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk2 k hk)
    | exact (show j = 192+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk3 k hk)
    | exact (show j = 256+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk4 k hk)
    | exact (show j = 320+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk5 k hk)
    | exact (show j = 384+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk6 k hk)
    | exact (show j = 448+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk7 k hk)
    | exact (show j = 512+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk8 k hk)
    | exact (show j = 576+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk9 k hk)
    | exact (show j = 640+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk10 k hk)
    | exact (show j = 704+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk11 k hk)
    | exact (show j = 768+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk12 k hk)
    | exact (show j = 832+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk13 k hk)
    | exact (show j = 896+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk14 k hk)
    | exact (show j = 960+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp chunk15 k hk)
  exact of_decide_eq_true v

def quickToken (a : Fin 4 → ℤ) (k : ℕ) : Bool :=
  if k < 1024 then decide (2400000 < fourSum (fun i => quickLower (a i * k)))
  else let e := permAt (k-1024)
       decide (∀ i, a (e i) = a (e 0)*target i)

def quickCell (P : Plane) (i j : ℕ) :=
  let p : ℤ := (i:ℤ) - P.rad
  let q : ℤ := (j:ℤ) - P.rad
  let a := ints P p q
  if squares p q > (P.limit : ℤ) then true
  else if !(0 < a 0 && 0 < a 1 && 0 < a 2 && 0 < a 3) then true
  else if p.gcd q != 1 then true
  else quickToken a (code P i j)

def quickRow (P : Plane) (i : ℕ) := (List.range (2*P.rad+1)).all (quickCell P i)

theorem quickRow_eq (P : Plane) (i : ℕ) : quickRow P i = rowOK P i := by
  unfold quickRow rowOK
  congr 1
  funext j
  simp only [quickCell,cellOK,quickToken,tokenValid,quickLower_eq]

end SinSum.FourScreen
