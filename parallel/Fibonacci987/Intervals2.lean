import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_2 : part (591796194074736028277*10^108) (591796194079*10^128) 179 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_0 : part 0 (10^179) 179 (tree root1) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_5 : part (51*10^57) (5917910000000000000000000000000000000000000000001*10^15) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_12 : part (9349*10^73) (59179619407423871*10^62) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_19 : part (59179619456643321334*10^65) (5917961940747360774*10^67) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_26 : part (59179619402490673777967987387162*10^59) (59661*10^86) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_33 : part (591796194074736028272206271054848*10^62) (59174636478324359197403*10^73) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_40 : part (591796144244455*10^84) (5917961940747360282722554417*10^71) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_47 : part (59179619407473602822247598055*10^73) (59179619407473602876499246602482791992736464*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_54 : part (59174636478324359197403823648*10^76) (59179619407473602827220101638095950691463702893000000001*10^49) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_61 : part (591796194074736028220649537576461489*10^71) (93493389049472146540272097220254350322*10^69) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_68 : part (59661416696*10^98) (5917961940747834611300338273531299356218*10^70) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_75 : part (5917911125101256342597*10^90) (5917961945481796738372704399402024184043095178572636*10^60) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_82 : part (59179192484435761835126565329283839568008*10^73) (59179192982733363240468045501126673677237200514432837*10^61) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a3_1 : part (2585196787417269560841682011679538524*10^77) (10^114) 114 (tree root3) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_3 : part (551773156469436610763979082201266828493893953*10^69) (10^114) 114 (tree root7) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_3 : part 1000000100000000010000 (101001*10^18) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_10 : part (10000000000000000000000000001*10^5) (1000000000000000000001*10^13) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_17 : part (10001*10^35) (100000000011*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_24 : part (500000000000000100001*10^21) (500000000000010000000000000100000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_31 : part 500000100000100000000000000000000000000100 (50000100000010000000000001*10^16) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_38 : part (54000000001001*10^29) (59000000000000001000000000000000001*10^8) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_45 : part (591700000001*10^33) 5912900000000000000000000000000000000000001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_52 : part (596614*10^41) (5917916000000000001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_59 : part (5917961900000100000000001*10^24) (541966809*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_66 : part (59179619400000001*10^34) (59179619450000000000001*10^28) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_73 : part (93493389044*10^41) (591746364783000000000001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_80 : part (5917961940686*10^41) (59179619407420000010000000001*10^25) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_87 : part (59179619407473001001*10^35) (5917961940747800000001000000000000001*10^18) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_94 : part (591796194074736000000000010000000000000000000001*10^8) (591796194566487*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_101 : part (591796194074736500000100000000000000000001*10^15) 591796199981708900000000000000000000000000000000000001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_108 : part (59179619407473607000000001000000000000000000001*10^11) (59179619456643321*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_115 : part (59179619407473602800000000000000000000000000000002*10^9) (591796194074736028001*10^38) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_122 : part (591796194074736023700000000000000000000000000000000001*10^6) (5917961940747360282000001*10^35) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_129 : part (59174636478816056382*10^41) (591796193414*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_136 : part (59661908*10^53) (5419668045712107201*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_143 : part (5917961940747360282770000001000000000000001*10^19) (59179619407478529798100001*10^36) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_150 : part (5917961940249067377791*10^41) (591796194074736027612*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_157 : part (934933890444990184951*10^42) 5419668045712107201005700000000000000000000000000000000000000010 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_164 : part (59179619407473602827225000000000000000000001*10^20) (591796194074736028272740000001*10^34) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_171 : part (591746364733413211481502*10^41) (5917911179531*10^52) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_178 : part (59179619407473651056119*10^42) (5917961945664332138391*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_185 : part (5917961442444550274430036*10^41) (5917961940681309*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_192 : part (591796194516603927*10^48) (5917966369316406994829268*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_199 : part (59179614424494722293197288*10^41) (59179619407423871546727006*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_206 : part (59179619407965309912394368000000000000000000000000001*10^14) (59179619998170896891066147*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_213 : part (591791117953*10^56) (591796194024901754741620621*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_220 : part (591796194074736077442915773*10^41) (591796194079603269832450116*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_227 : part (59129888126970677136247*10^46) (5917468564809*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_234 : part 591796194074736028272206271500000000000000000001000000000000000000100 (59179619407473602827220627690000000000000000000000000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_241 : part (93493389049472146545402543*10^43) (541966804073907815179*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_248 : part (59179619407473104524415696675*10^41) (59179619407473602827164565735*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_255 : part 5917961940796530991239436895700000000000000000000000000000000000000100 (5917961999812007651156312*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_262 : part (5917463647832430936717*10^49) (59179111204668676065045568*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_269 : part 59179619407473602827220101638500000000000000000000000000000000100001000 (59179619407473602827220101638500010000000000001*10^24) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_276 : part (591796686761921192501026473651*10^41) (59661416691597518*10^54) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_283 : part (5917961442444057944658889065891*10^41) (5917961940249062394763483812789*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_290 : part (5917961940747360282727796056056000000000000000001*10^23) (59179619407473602827277965437*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_297 : part (59661416691548348845540792352*10^43) (93493389049472146545459158441911*10^40) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_304 : part (59179614424445552579325195131553*10^41) (5917961940249067377270724195267*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_311 : part (5917961940747360282206495370847600100000000000000000000001*10^15) (591796194074736028225561*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_318 : part (596614161932*10^61) (596663336634980952*10^55) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_325 : part (59179111204668676539473958721*10^45) (591796144244455520585161105566313*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_332 : part (5917961940747360230175328740951290000000000000000000000000001*10^13) (59179619407473602301753287409512901*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_339 : part (59179619948340516872963903*10^48) (591796686263628282818391483871628*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_346 : part (59129888126970138742567997*10^49) (5917463647832430753608190556960891*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_353 : part (5917961940747365419705920545*10^47) (5917961940747365916408*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_360 : part (59179619407473659175*10^55) (5917961940747807883962147966*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_367 : part (934933890494721932504464556064198*10^42) (9831135109912055912769415318144*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_374 : part (59179614424440396801715156874938*10^44) (59179619402495318014072257*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_381 : part (5917961940747834616382366323883308300000000000000000001000000000000001*10^6) (59179619407478346163823663238833088000000000000000000000000000000010001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_388 : part (59179619407960143358897357304174326*10^41) (5917961945664806566035175877333*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_395 : part (541966804576423231997642048641990205*10^41) (5912480619730573041284071109*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_402 : part (591796194029640173382768537741316427*10^41) (59179619407449732672695532171092*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_409 : part (591796194079470454875763133355983124000000000000001*10^26) (591796194079470454875763133355983129000000000000000000000001000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_416 : part (5917961945612775448627841*10^52) (5917961999864423*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_423 : part (5419668040035608056517784020083969486*10^41) (591293809605611202549312629*10^51) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_430 : part (5917961940409668683333173249105280472*10^41) (59179619454319664573240151835*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_437 : part (5917961945481796738372704349189936498*10^41) (591796194548179673837270439990032748601*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_444 : part (5917961945481796787542423849514916488*10^41) (591796194548661470524563660586*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_451 : part (93493389096187588281761659311315005*10^43) (54196635830441372473852410057*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_458 : part (59179165118666390531235*10^56) (59179614241307172993677729228686732177*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_465 : part (59179614241805475756472003645660449782*10^41) (59179614241805475756472053973209651829*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_472 : part (5917961424180547575696474504837*10^48) (59179614241854640497169*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_479 : part (591796634115291952392205484587031017570000000001*10^31) (59661411488436245521*10^59) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_486 : part (591293621330246138323385732448641556386*10^41) (5917411090771452481*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_493 : part (59179192982235065648953840943551643263300000000000000000000000000000000001*10^6) (591791929827333134106098940816506216687*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_500 : part (59179192982733363240468045501126673677700000000001*10^30) (591791929827333632404680455016133920009*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_507 : part (591791929827338559328666894851*10^50) (5917919298273877295*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_514 : part (596619843439320793845119741*10^53) (934938561460844712623446073459*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a4_1 : part (13459868297445025761203838010139350077*10^42) (10^80) 80 (tree root4) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_6 : part 25851967874172695608416820116483426429400000000000000000000000000000000000000200 (25851967874172695608416820116483426429400001000000000001*10^24) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_13 : part (2585196787729129383740376883560852774260000000000000001*10^25) (2585199807327306421593648247636519*10^46) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_0 : part 0 (93628799205405*10^66) 80 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_0 : part 0 (1784620490469927814439628035881345*10^45) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_7 : part (5517731020810641210797637721987*10^49) (55177315102124958994915833866591*10^48) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_14 : part (55177315646943116841167333514563032701*10^42) (55177315646943116841167387402643776241900000000000000000000001*10^18) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_21 : part (5517731564694311684161301*10^55) (5517731564694311684661953035272128715*10^43) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_28 : part (55177315691565639809641218379903002944*10^42) (551773602684761731967724744675349083*10^44) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a14_0 : part 0 (10^80) 80 (tree root14) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a18_0 : part 0 (10^80) 80 (tree root18) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_0 : part 0 1000010011 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_7 : part 10000100000010100 (21000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_14 : part 11100000000000001000 100000001000000011000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_21 : part (10000000001011*10^9) (100001001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_28 : part (40000000000001*10^11) 5000000000000000100000200 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_35 : part (5000000010000000011*10^6) (500000001100001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_42 : part (5000010101*10^15) 5000100000000001000020000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_49 : part 5010000000000010000000200 5010000010000001000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_56 : part (52000001000000001*10^8) (540000000000000000201*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_63 : part 59000010000000000001010000 (590021*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_70 : part 591001001000000000000001000 (595000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_77 : part 5419000100000000000000000001 5912000000000000110000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_84 : part 5917000100000000010000000001 5917011000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_91 : part (591740000000001*10^14) (591740000010000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_98 : part (591791000010001*10^14) (596660000001001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_105 : part 591791000000000010000000000010 (59179100000011*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_112 : part (59179610000000000011*10^10) 596619000000000000000100000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_119 : part (59178060001*10^20) (5917955*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_126 : part 5917966000001000000000001010000 (5917966001000000000001001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_133 : part (59113387*10^24) (59129888000000001001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_140 : part (5917961401*10^22) 59179619000000000000000000101000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_147 : part 59661460000000000000000000000010 (934933840101*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_154 : part (5917468511*10^23) (5917911170001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_161 : part (59179619900000000000001*10^10) 591796199000000010000000100010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_168 : part (9349338900001*10^20) (98311351*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_175 : part 5917911120000000000000000000000200 (59179116120000000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_182 : part 5917961945000000000000001001000001 5917961945000000010000000000001010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_189 : part (596614166900001*10^19) (9349338406000000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_196 : part (5912988812600100001*10^16) (5917463647300000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_203 : part (591796194020000010000000000001*10^5) 59179619402001000000000000100010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_210 : part 59179619456000001000000000000000100 (591796199980000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_217 : part (436630095464*10^24) (541966804028*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_224 : part 591780688354000000000000000000000001 (59179111204600011*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_231 : part 591796194074000100000000010000010000 (5917961940740110000000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_238 : part (59179619998100000000000001*10^10) (591796681783*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_245 : part (983162789511*10^24) (5419618215436*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_252 : part (5917463647832001*10^21) (5917806883543*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_259 : part 5917961940742000000000100000000000011 5917961940742000001000000100000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_266 : part (591796194074710001*10^19) (5917961940796001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_273 : part (596614166969*10^25) (934933392191400000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_280 : part (58519052438397*10^24) (5912983331*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_287 : part (59179111297067*10^24) 59179614424440000000000000000001000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_294 : part (591796194074730000010000001*10^11) (5917961940747300100000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_301 : part (59179619407965000000101*10^15) (59179619456648000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_308 : part (59661908348808*10^24) (93493373533*10^27) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_315 : part (541966853741924*10^24) (5901465230886880000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_322 : part (591791112046133*10^24) (5917911120466860001000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_329 : part (591796194074675000000000001*10^12) (5917961940747310000000000101*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_336 : part 591796194074736001000000000000000010000 (591796194074736100000010000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_343 : part (5917966867111060000000000001*10^11) 591796686761926000100000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_350 : part (934938718366173*10^24) (983605217096279*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_357 : part (5912988756531909*10^24) (591298881269701800000000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_364 : part (5917911129706201*10^24) (5917960399085379*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_371 : part (5917961940747315000000000001001*10^9) 5917961940747360000000000000200000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_378 : part 5917961940747365000100000000100000000010 (591796194074736502*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_385 : part (591796199981708910000000000000001*10^7) (5917966867160287*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_392 : part (934933890494223600000000001*10^13) (9349338904947263*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_399 : part (5419668537419296500000000001*10^13) (59014652308360187*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_406 : part (59174636478324351*10^24) (59178018015107014*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_413 : part (59179619341417455000000000001*10^12) (59179619402490626000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_420 : part (5917961940747365400000001000001*10^10) (5917961940747365400002000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_427 : part (591796194074785710000000000000010001*10^5) (59179619407960373*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_434 : part (59179668676142331001*10^21) (59179668676192166000010000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_441 : part 93493389049472193000000010000000000010000 (93493389049964885000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_448 : part (541966809493*10^30) (58519052433*10^31) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_455 : part (5917463647776847*10^26) (59174636478329093500000002*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_462 : part 591796144244403968000000000000000000000101 (591796144293622857*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_469 : part (5917961940747778550000000000001*10^11) (59179619407478341600001000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_476 : part 591796194074783466000000100000100000010000 591796194074783466000100100000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_483 : part (5917961945664806510000000001*10^14) (5917961949*10^32) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_490 : part (5966141619324037*10^26) (596614166915431353000001000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_497 : part (934938718366629762*10^24) (9831135109912574611*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_504 : part (58519007680661253*10^26) (59124806192322707*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_511 : part (59174636478847905690000000001*10^14) (59174636478897735921000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_518 : part (5917961442491833551*10^24) (591796144249199851800000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_525 : part (5917961940794201262000000000000000001*10^6) (59179619407942062451*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_532 : part 5917961940794704548000000000000000001000100 5917961940794704548000000001000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_539 : part (5917961940794753718010000000001*10^12) (59179619407996215100001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_546 : part (5917966369855546408*10^24) (59179668676611734*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_553 : part (5966633366346943489*10^24) (9349333921468566986*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_560 : part (54146850611508*10^30) (541966306296*10^32) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_567 : part (5912938588743307511*10^25) (591298881235467358*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_574 : part (59174636426762928279001*10^21) (5917468*10^37) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_581 : part (59179614471883*10^30) (591796144718888133490000000000010000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_588 : part (591796194543196645780000000000010000001*10^5) (59179619454812436222*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_595 : part (591796194548179673330000000000000001*10^8) 59179619454817967383000000000000000000000210 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_602 : part 59179619454817967388000001000010000000000010 (59179619454817967388001000001*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_609 : part (591796198*10^35) (59179619946514162974000000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_616 : part (5966141504*10^34) (596614166493182686*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_623 : part (93493389096187588275*10^24) (934933890961875887780000000000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_630 : part (54196685660229204*10^28) (54196685660727557110900000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_637 : part (591298839555202113046*10^24) (59129883955520261134900100000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_644 : part (5917463613512*10^32) (591791114576112*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_651 : part (591796142402597212683*10^24) (59179614241307172993100001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_658 : part 591796142418054707739000010000000000000000001 591796142418054752581100000000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_665 : part (59179614241805475756401000000000001*10^10) 591796142418054757569000000000000000010010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_672 : part 591796142418546454702000000000000000001000001 (5917961424185464596240000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_679 : part (591796147334465*10^30) (5917961473350261395170000000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_686 : part (59179663411529195178*10^25) (5917966341152919523971*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_693 : part (5966141630640866787741*10^23) (596663383001874886151*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_700 : part (934982028763113051087*10^24) (9831135623956305*10^29) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_707 : part (541961176721495937758*10^25) (5419660445757867316044*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_714 : part (5912936213893168*10^30) (5912936705009786374681*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_721 : part (5917460260912704133614*10^24) (5917903782189913846701*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_728 : part (5917919248443571101536*10^24) 5917919248443576183517000000000001000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_735 : part (591791929822350651407001*10^22) (59179192982235065648950000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_742 : part 5917919298273336324041000010000000010000010000 5917919298273336324041010000000000000001000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_749 : part (591791929827333632453300000000001*10^13) (59179192982733363294501*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_756 : part 5917919298273828026444000000000010000000000100 (5917919298273828075619*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_763 : part (5917919780070751933303*10^24) (591791978007573491927200000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_770 : part (591796846890688251114*10^25) (5961116458861473*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_777 : part (9344303638104032306266*10^24) (9349379018418295189023*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_784 : part (9831187592227634870425*10^24) (10^46) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a3_0 : part 0 (10^46) 46 (tree root3) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_5 : part (1345986829744557098677*10^24) (1345986879818210327577*10^24) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_1 : part (25173806939*10^35) (2517387474322848822315000000001001*10^12) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_8 : part (258519600047608204051600000001000001*10^10) (2585196000788932853466*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_15 : part (2585196787413508756141*10^24) (258519678741726278965100000000000001*10^10) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_22 : part (2585196787417269563282*10^24) (25851967874172695910470000010000000000001*10^5) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_29 : part (258519678775041536504*10^25) (25851998070154466080840000001000001*10^11) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_36 : part (2588216333794575983441*10^24) (2588247529620564803765*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_43 : part (56528352187627717725*10^26) (565283836*10^37) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a13_0 : part 0 (10^46) 46 (tree root13) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_4 : part (9362822015261649986267000000001*10^15) (936287423891736225525*10^25) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_11 : part (9362879920597297021499*10^24) (936287997205082429007*10^25) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a18_2 : part (72597717731172339*10^29) (725977177938410092284100000000010000001*10^7) 46 (tree root18) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_2 : part (178462049041554934049*10^24) (17846204904699278144300000000001000001*10^7) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_9 : part (5072907572497313771618*10^24) (50729510609610306*10^29) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_16 : part (55123927174224962470890000001*10^17) (55123927174224962915670001000000000001*10^8) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_23 : part (5517296689820259161941000000001*10^15) (5517296689820259617071*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_30 : part (5517731510217834647190100000000000001*10^9) (5517731510217889164275*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_37 : part (5517731564640928669326*10^24) 5517731564694311140331100000000000000000000100 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_44 : part (5517731564694311684111100000001*10^15) (551773156469431168411600000000000101*10^10) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_51 : part (551773156469431168966200000001000000001*10^7) (5517731564694312714719*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_58 : part (5517731564699328952203*10^24) (55177315646998628374121000000000000000001*10^5) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_65 : part (551773602140986966*10^28) (55177360268476173142341*10^23) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_72 : part 5517786086128326794085001000000000000000000010 (5517786086173938228593*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_79 : part (5562353041912348757824*10^24) (55623535959035749139970001*10^20) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a24_0 : part 0 (10^46) 46 (tree root24) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_4 : part (63712007940275984639*10^25) (637120079454781496319*10^24) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_11 : part (6371779847383500137371*10^23) (637699127509130698509*10^24) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a31_0 : part 0 (10^46) 46 (tree root31) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a38_0 : part 0 (10^46) 46 (tree root38) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a41_0 : part 0 (10^46) 46 (tree root41) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a46_2 : part (35830009415191913*10^29) (3583000941733419133192*10^24) 46 (tree root46) 0 = true := by decide +kernel
end LowFive
