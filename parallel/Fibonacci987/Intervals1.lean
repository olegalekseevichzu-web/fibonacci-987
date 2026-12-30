import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_1 : part (59179619407473602822*10^94) (591796194074736028277*10^108) 179 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_8 : part (59179619454817967383727043999003279894479491831844400411251501844445099087463165910727*10^91) (10^179) 179 (tree root0) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_4 : part (5000000000000001000000000000000000000000000001*10^13) (51*10^57) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_11 : part (591796194074736023*10^58) (9349*10^73) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_18 : part (59179668676192114*10^67) (59179619456643321334*10^65) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_25 : part (59179619407473602827220627105489*10^58) (59179619402490673777967987387162*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_32 : part (93493389049472146545402543009603134*10^59) (591796194074736028272206271054848*10^62) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_39 : part (59179619407473602827712324399400492*10^63) (591796144244455*10^84) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_46 : part (59179619998170896891066645477*10^72) (59179619407473602822247598055*10^73) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_53 : part (5917961940747360287649924144624586*10^70) (59174636478324359197403823648*10^76) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_60 : part (59179619407473602822014133427973992632716194144*10^60) (591796194074736028220649537576461489*10^71) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_67 : part (591796194074736591706856575136868404163626752*10^64) (59661416696*10^98) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_74 : part (59179619407947537184761482384616304758903773646*10^64) (5917911125101256342597*10^90) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_81 : part (591796142900846*10^98) (59179192484435761835126565329283839568008*10^73) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a3_0 : part 0 (2585196787417269560841682011679538524*10^77) 114 (tree root3) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_2 : part (55177315646943116841167387946428446611163220659*10^67) (551773156469436610763979082201266828493893953*10^69) 114 (tree root7) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_2 : part (1000001000001*10^6) 1000000100000000010000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_9 : part (101*10^29) (10000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_16 : part (2*10^38) (10001*10^35) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_23 : part (50000000000000000100100000000001*10^10) (500000000000000100001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_30 : part (5000000100000010000001*10^20) 500000100000100000000000000000000000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_37 : part (511000000000000000000000001*10^15) (54000000001001*10^29) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_44 : part (5912001000000000000000000000000000000001*10^5) (591700000001*10^33) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_51 : part (59179600000000000000000000001000000000001*10^6) (596614*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_58 : part (59179614100000000000001*10^26) (5917961900000100000000001*10^24) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_65 : part (59179614420001*10^37) (59179619400000001*10^34) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_72 : part (591796194070001*10^37) (93493389044*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_79 : part (5912988812697000000000000000000000000000001*10^11) (5917961940686*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_86 : part (59179619407473000000000000000000000000000010000001*10^5) (59179619407473001001*10^35) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_93 : part (59179619407473100001*10^36) (591796194074736000000000010000000000000000000001*10^8) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_100 : part (5917961940747360100000000000000000000001*10^17) (591796194074736500000100000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_107 : part (5917961940747360200011*10^36) (59179619407473607000000001000000000000000000001*10^11) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_114 : part (5917961940747360230000000000000000000100000000001*10^10) (59179619407473602800000000000000000000000000000002*10^9) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_121 : part (5917961442449472229*10^41) (591796194074736023700000000000000000000000000000000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_128 : part (585190574114214*10^46) (59174636478816056382*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_135 : part (59179619998170896891000000000000000000000000000000001*10^8) (59661908*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_142 : part (591796194074736028272010000000001*10^29) (5917961940747360282770000001000000000000001*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_149 : part (591791112046686765633400000000000000000001*10^21) (5917961940249067377791*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_156 : part (5917966867619211920192000000000000000000000000000000000001*10^5) (934933890444990184951*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_163 : part (59179619407473602827220000000000000011*10^26) (59179619407473602827225000000000000000000001*10^20) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_170 : part (54688382*10^57) (591746364733413211481502*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_177 : part (59179619407473602827225000000000000000000000000000001*10^12) (59179619407473651056119*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_184 : part (59174636478329276169353*10^43) (5917961442444550274430036*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_191 : part (5917961940747365100793405*10^41) (591796194516603927*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_198 : part (59179111204668671580310845*10^41) (59179614424494722293197288*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_205 : part (59179619407473607744783*10^44) (59179619407965309912394368000000000000000000000000001*10^14) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_212 : part 59174636478324359197403359600000000000000000000000000000000000000010 (591791117953*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_219 : part (591796194074736028272206763001*10^38) (591796194074736077442915773*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_226 : part (5419668094981811*10^53) (59129888126970677136247*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_233 : part (59179619407473602827220627100000000000001001*10^25) 591796194074736028272206271500000000000000000001000000000000000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_240 : part (5966141669154834386256477312*10^41) (93493389049472146545402543*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_247 : part (59179619402490673777967982176*10^41) (59179619407473104524415696675*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_254 : part (591796194074736510079390393180000000000000000001*10^22) 5917961940796530991239436895700000000000000000000000000000000000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_261 : part (59129888126472872624122162*10^45) (5917463647832430936717*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_268 : part (59179619407473602827220101638000000000000000000001*10^21) 59179619407473602827220101638500000000000000000000000000000000100001000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_275 : part (591796199981708968910611463*10^44) (591796686761921192501026473651*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_282 : part (59179111204618846282892717899*10^43) (5917961442444057944658889065891*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_289 : part (591796194074736028272779605605100000000001*10^30) (5917961940747360282727796056056000000000000000001*10^23) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_296 : part (5917966867619211920197979773327*10^41) (59661416691548348845540792352*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_303 : part (59179111204668676568082288049183*10^41) (59179614424445552579325195131553*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_310 : part 5917961940747360282206495370847600000000000000000000000000000100000010000 (5917961940747360282206495370847600100000000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_317 : part (59179663698*10^62) (596614161932*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_324 : part (59174636478373529380495519373*10^45) (59179111204668676539473958721*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_331 : part 59179619407473602301753287409512400000000000000000100000000000000000000001 (5917961940747360230175328740951290000000000000000000000000001*10^13) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_338 : part (591796194079653099874251195963*10^44) (59179619948340516872963903*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_345 : part (59014652308868380167306392377*10^46) (59129888126970138742567997*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_352 : part (5917961940747315196777072235913647*10^41) (5917961940747365419705920545*10^47) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_359 : part (5917961940747365917068565751368689000000000001*10^29) (59179619407473659175*10^55) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_366 : part (59661416691548395715429177771231141*10^40) (934933890494721932504464556064198*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_373 : part (59179111204663411947998326870755374*10^41) (59179614424440396801715156874938*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_380 : part (59179619407478346163823663222337363*10^41) (5917961940747834616382366323883308300000000000000000001000000000000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_387 : part (59179619407478838850028638419783*10^44) (59179619407960143358897357304174326*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_394 : part (934938718366629718788475556*10^49) (541966804576423231997642048641990205*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_401 : part (5917961442496816*10^61) (591796194029640173382768537741316427*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_408 : part (5917961940794704548757631333543335*10^43) (591796194079470454875763133355983124000000000000001*10^26) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_415 : part (5917961940799123217892401873846746*10^43) (5917961945612775448627841*10^52) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_422 : part (98311351099644*10^63) (5419668040035608056517784020083969486*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_429 : part (5917961447188881334419646835169527403*10^41) (5917961940409668683333173249105280472*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_436 : part (5917961945481796738322973019469870858*10^41) (5917961945481796738372704349189936498*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_443 : part (591796194548179673837762136687225*10^45) (5917961945481796787542423849514916488*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_450 : part (93443559706*10^67) (93493389096187588281761659311315005*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_457 : part (59179116938942625*10^62) (59179165118666390531235*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_464 : part (591796142418054757558124814142*10^49) (59179614241805475756472003645660449782*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_471 : part (591796142418054757564725456753146587*10^43) (5917961424180547575696474504837*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_478 : part (59179619168776847704288523030946386776*10^41) (591796634115291952392205484587031017570000000001*10^31) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_485 : part (590141310072118032571838799148808437*10^44) (591293621330246138323385732448641556386*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_492 : part (5917919293290350405906*10^58) (59179192982235065648953840943551643263300000000000000000000000000000000001*10^6) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_499 : part (5917919298273336324046804550112667367720000010000001*10^28) (59179192982733363240468045501126673677700000000001*10^30) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_506 : part (591791929827333681673821215586613780351*10^41) (591791929827338559328666894851*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_513 : part (59661486045345359803180641591161290488*10^42) (596619843439320793845119741*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a4_0 : part 0 (13459868297445025761203838010139350077*10^42) 80 (tree root4) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_5 : part (258519678741726956016*10^59) 25851967874172695608416820116483426429400000000000000000000000000000000000000200 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_12 : part (2585196787417571520695777106730737024*10^43) (2585196787729129383740376883560852774260000000000000001*10^25) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a7_0 : part 0 (10^80) 80 (tree root7) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a11_0 : part 0 (10^80) 80 (tree root11) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_6 : part (5517296689820259161941796960007521*10^46) (5517731020810641210797637721987*10^49) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_13 : part (551773156469431168411139940317338792*10^44) (55177315646943116841167333514563032701*10^42) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_20 : part (551773156469431168411673879910400252956*10^41) (5517731564694311684161301*10^55) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_27 : part (551773156572936760027009845857327440096*10^41) (55177315691565639809641218379903002944*10^42) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a13_0 : part 0 (10^80) 80 (tree root13) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a17_0 : part 0 (10^80) 80 (tree root17) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a24_0 : part 0 (10^80) 80 (tree root24) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_6 : part (10100001001*10^5) 10000100000010100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_13 : part (1000010101*10^10) 11100000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_20 : part (200000000001*10^10) (10000000001011*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_27 : part (102000000001*10^12) (40000000000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_34 : part 5000000001000100000002000 (5000000010000000011*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_41 : part 5000010000002000000000001 (5000010101*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_48 : part (5001100000001*10^12) 5010000000000010000000200 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_55 : part (510100000000000001*10^7) (52000001000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_62 : part 59000000001000000001001000 59000010000000000001010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_69 : part (5910000011*10^17) 591001001000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_76 : part (983*10^24) 5419000100000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_83 : part (59170000000110001*10^11) 5917000100000000010000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_90 : part (59168*10^24) (591740000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_97 : part 59179001000000000001000000100 (591791000010001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_104 : part (59174600010000000000001*10^7) 591791000000000010000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_111 : part 591796000101000000000000010000 (59179610000000000011*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_118 : part (5917457*10^24) (59178060001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_125 : part (59179660000000000101*10^11) 5917966000001000000000001010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_132 : part (54196680001*10^21) (59113387*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_139 : part 59179614000010000000000010000001 (5917961401*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_146 : part (59616508*10^24) 59661460000000000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_153 : part (5917463190000000000000001*10^8) (5917468511*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_160 : part (59179619401001*10^19) (59179619900000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_167 : part (596619038*10^24) (9349338900001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_174 : part (5917463642000010001*10^15) 5917911120000000000000000000000200 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_181 : part 5917961940010000100000000000000010 5917961945000000000000001001000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_188 : part (5966085503*10^24) (596614166900001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_195 : part (59129872615*10^24) (5912988812600100001*10^16) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_202 : part (5917961940200000000001001*10^10) (591796194020000010000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_209 : part (591796194071000000010001*10^11) 59179619456000001000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_216 : part 93493389093000000000000000000000010 (436630095464*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_223 : part (591746364783000000011*10^15) 591780688354000000000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_230 : part (591796194074000000012*10^15) 591796194074000100000000010000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_237 : part (5917961945610001*10^20) (59179619998100000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_244 : part (93493389049901000001*10^16) (983162789511*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_251 : part (5917308580738*10^24) (5917463647832001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_258 : part (5917961940736*10^24) 5917961940742000000000100000000000011 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_265 : part (59179619407470010000000000011*10^8) (591796194074710001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_272 : part (5966141669153*10^24) (596614166969*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_279 : part (54196680457126000010001*10^15) (58519052438397*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_286 : part (5917911120466300000000001*10^13) (59179111297067*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_293 : part (591796194074730000000001*10^14) (591796194074730000010000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_300 : part (5917961940747810000100000001*10^10) (59179619407965000000101*10^15) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_307 : part (59661416691543000010000000001*10^9) (59661908348808*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_314 : part (54196680457121001*10^22) (541966853741924*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_321 : part (59174636478373001*10^22) (591791112046133*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_328 : part 591796194074233000000000000000100000001 (591796194074675000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_335 : part 591796194074736000000200000000000010000 591796194074736001000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_342 : part 591796199981708000001000000000000000010 (5917966867111060000000000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_349 : part (9349338904947260000000000000000001*10^5) (934938718366173*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_356 : part (59124806147001*10^26) (5912988756531909*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_363 : part (591791112046686200000001*10^16) (5917911129706201*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_370 : part (5917961940742387001*10^21) (5917961940747315000000000001001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_377 : part (59179619407473650000000200000000001*10^5) 5917961940747365000100000000100000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_384 : part (59179619998169*10^26) (591796199981708910000000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_391 : part (93443559758*10^29) (934933890494223600000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_398 : part (5419668045712102500010000000001*10^10) (5419668537419296500000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_405 : part (5917463647821*10^28) (59174636478324351*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_412 : part (59179614424499691*10^24) (59179619341417455000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_419 : part 59179619407473654000000000000010000010010 (5917961940747365400000001000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_426 : part (591796194074736590100000002*10^14) (591796194074785710000000000000010001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_433 : part (59179619998662546*10^24) (59179668676142331001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_440 : part (9349333970198878*10^25) 93493389049472193000000010000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_447 : part (541966804571262850000100000001*10^12) (541966809493*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_454 : part (59174138175514*10^28) (5917463647776847*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_461 : part (591796039908584358*10^24) 591796144244403968000000000000000000000101 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_468 : part (591796194074733631000000001000000001*10^6) (5917961940747778550000000000001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_475 : part 591796194074783466000000000001000010000100 591796194074783466000000100000100000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_482 : part (591796194079650608*10^24) (5917961945664806510000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_489 : part (591796686766895408*10^24) (5966141619324037*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_496 : part (934933890494778075010000000000000001*10^6) (934938718366629762*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_503 : part (5419668094934941816*10^24) (58519007680661253*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_510 : part (5917463149586963589*10^24) (59174636478847905690000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_517 : part (5917955344084843542001*10^21) (5917961442491833551*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_524 : part (5917961940744973267000000001*10^15) (5917961940794201262000000000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_531 : part (59179619407947045430100000000000000001*10^5) 5917961940794704548000000000000000001000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_538 : part (5917961940794752162*10^24) (5917961940794753718010000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_545 : part (591796199986442305501*10^22) (5917966369855546408*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_552 : part (5966141669151973489*10^24) (5966633366346943489*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_559 : part (436132782657*10^32) (54146850611508*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_566 : part (59014652355782234188*10^24) (5912938588743307511*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_573 : part (59174636426762923291000001*10^18) (59174636426762928279001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_580 : part (59179603948107069461*10^24) (59179614471883*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_587 : part (5917961945431916627500000000001*10^13) (591796194543196645780000000000010000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_594 : part (5917961945481796230100100001*10^16) (591796194548179673330000000000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_601 : part 59179619454817967388000000000100000001001000 59179619454817967388000001000010000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_608 : part 59179619459734939239000000000000010000001000 (591796198*10^35) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_615 : part (59179668673755*10^30) (5966141504*10^34) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_622 : part (93493389091105555154*10^24) (93493389096187588275*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_629 : part (541966806378686434077*10^24) (54196685660229204*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_636 : part (59129883457714*10^31) (591298839555202113046*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_643 : part (591746312181044470276000000000000000001*10^6) (5917463613512*10^32) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_650 : part (5917961368024390670210000000000000001*10^8) (591796142402597212683*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_657 : part (591796142418054702253*10^24) 591796142418054707739000010000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_664 : part (59179614241805475756400001000001*10^13) (59179614241805475756401000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_671 : part (59179614241805967453600000001*10^16) 591796142418546454702000000000000000001000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_678 : part (591796142900890174433*10^24) (591796147334465*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_685 : part (591796196505789029704*10^24) (59179663411529195178*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_692 : part 596614114884367870581000000000000000000010000 (5966141630640866787741*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_699 : part (9349338972793322*10^29) (934982028763113051087*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_706 : part (54196112755175390284481*10^23) (541961176721495937758*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_713 : part (591293621330246625108201*10^22) (5912936213893168*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_720 : part (5917411582473800209936*10^24) (5917460260912704133614*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_727 : part (5917919138139312305617*10^24) (5917919248443571101536*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_734 : part (59179192976137666*10^29) (591791929822350651407001*10^22) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_741 : part 5917919298273336324041000000001000010000001000 5917919298273336324041000010000000010000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_748 : part 5917919298273336324090000000000000010000000001 (591791929827333632453300000000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_755 : part (59179192982733855932860000000010000000001*10^5) 5917919298273828026444000000000010000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_762 : part (5917919298765087996793*10^24) (5917919780070751933303*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_769 : part (591796846841419060037600001*10^19) (591796846890688251114*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_776 : part (5966198926095107000503*10^24) (9344303638104032306266*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_783 : part (934987736523*10^34) (9831187592227634870425*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a2_0 : part 0 (10^46) 46 (tree root2) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_4 : part 1345986829744502576125000000000000000000001000 (1345986829744557098677*10^24) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_0 : part 0 (25173806939*10^35) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_7 : part (258515917937*10^34) (258519600047608204051600000001000001*10^10) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_14 : part (25851967874104881611*10^26) (2585196787413508756141*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_21 : part (2585196787417269560844*10^24) (2585196787417269563282*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_28 : part (2585196787729129383062*10^24) (258519678775041536504*10^25) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_35 : part 2588216333791456390118000000000000000001001000 (2588216333794575983441*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_42 : part (5652835218762093199449000001*10^18) (56528352187627717725*10^26) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_0 : part 0 (10^46) 46 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_3 : part (9362300872490869301968*10^24) (9362822015261649986267000000001*10^15) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_10 : part (9362879920545218508836*10^24) (9362879920597297021499*10^24) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a18_1 : part (7256829840583743866*10^27) (72597717731172339*10^29) 46 (tree root18) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_1 : part (173029743*10^36) (178462049041554934049*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_8 : part (50284735889067541078*10^26) (5072907572497313771618*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_15 : part (5512392272647622187372*10^24) (55123927174224962470890000001*10^17) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_22 : part (5517296689385320014521*10^24) (5517296689820259161941000000001*10^15) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_29 : part (5517731510212941025722*10^24) (5517731510217834647190100000000000001*10^9) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_36 : part (5517731564640923118178*10^24) (5517731564640928669326*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_43 : part (55177315646943116841110002001*10^17) (5517731564694311684111100000001*10^15) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_50 : part (5517731564694311684662*10^24) (551773156469431168966200000001000000001*10^7) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_57 : part 5517731564694866700446000001000000000000001000 (5517731564699328952203*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_64 : part (5517731623612546158827*10^24) (551773602140986966*10^28) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_71 : part (5517786086128326740692*10^24) 5517786086128326794085001000000000000000000010 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_78 : part (55623530408872912164880010000001*10^14) (5562353041912348757824*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a23_0 : part 0 (10^46) 46 (tree root23) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_3 : part (63712002985988*10^31) (63712007940275984639*10^25) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_10 : part (637125761087830023*10^27) (6371779847383500137371*10^23) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a30_0 : part 0 (10^46) 46 (tree root30) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a37_0 : part 0 (10^46) 46 (tree root37) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a40_4 : part (4325464988741286710543*10^24) (10^46) 46 (tree root40) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a46_1 : part (3572888700016035205262000000001*10^15) (35830009415191913*10^29) 46 (tree root46) 0 = true := by decide +kernel
end LowFive
