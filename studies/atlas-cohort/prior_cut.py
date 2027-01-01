"""Reconstruct earlier proof labels for historical candidate rosters."""


def before_gain(rows):
    for row in rows:
        if row['study']=='Gain finish':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_2000(rows):
    before_gain(rows)
    for row in rows:
        if row['study']=='Through 2M':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_switch(rows):
    before_2000(rows)
    for row in rows:
        if row['study']=='Corner switch':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_1600(rows):
    before_switch(rows)
    for row in rows:
        if row['study']=='Through 1.6M':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_1300(rows):
    before_1600(rows)
    for row in rows:
        if row['study']=='Through 1.3M':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_million(rows):
    before_1300(rows)
    for row in rows:
        if row['study']=='Through 1M':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_short700(rows):
    before_million(rows)
    for row in rows:
        if row['study']=='Through 700k':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_short508(rows):
    before_short700(rows)
    for row in rows:
        if row['study']=='Through 508349':
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_short350(rows):
    before_short508(rows)
    for row in rows:
        if row['study'] in ('Through 350k','Period 328'):
            row.update(blank_status='survey only',study='',segmented_clock='')


def before_control(rows):
    before_short350(rows)
    for row in rows:
        if row['rule']=='LLRRRRLRRLRLRLRR':
            row['blank_status'] = 'conditional on entrance'
        if row['study'] in ('Short 19','Rigid 19'):
            row['blank_status'] = 'survey only'
